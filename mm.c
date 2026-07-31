/*
 * mm.c - Segregated explicit free-list allocator.
 *
 * Block format (all block sizes are multiples of 8 bytes):
 * - Header: 4 bytes, stores block size and allocation bit.
 * - Payload:
 *   - Allocated block: user payload.
 *   - Free block: predecessor and successor pointers for an explicit list.
 * - Footer: 4 bytes, stores the same packed value as the header.
 *
 * Invariants checked by mm_checkheap:
 * - Prologue and epilogue are present and marked allocated.
 * - Every block is 8-byte aligned and lies within the heap.
 * - Header and footer agree on every block.
 * - No two consecutive free blocks remain uncoalesced.
 * - Every block in segregated free lists is marked free and lies in-heap.
 * - Free-list predecessor/successor links are consistent.
 * - The number of free blocks in the heap equals the number in lists.
 *
 * Design:
 * - Segregated free lists with LIFO insertion.
 * - Immediate coalescing on free/heap extension.
 * - First fit across size classes.
 * - Realloc grows in place when possible, otherwise alloc/copy/free.
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "mm.h"
#include "memlib.h"

/* do not change the following! */
#ifdef DRIVER
#define malloc mm_malloc
#define free mm_free
#define realloc mm_realloc
#define calloc mm_calloc
#endif

#define WSIZE 4
#define DSIZE 8
#define ALIGNMENT 8
#define CHUNKSIZE (1 << 12)
#define LISTLIMIT 16

#define MAX(x, y) ((x) > (y) ? (x) : (y))
#define ALIGN(size) (((size) + (ALIGNMENT - 1)) & ~0x7)
#define PACK(size, alloc) ((size) | (alloc))

#define GET(p) (*(unsigned int *)(p))
#define PUT(p, val) (*(unsigned int *)(p) = (unsigned int)(val))

#define GET_SIZE(p) (GET(p) & ~0x7)
#define GET_ALLOC(p) (GET(p) & 0x1)

#define HDRP(bp) ((char *)(bp)-WSIZE)
#define FTRP(bp) ((char *)(bp) + GET_SIZE(HDRP(bp)) - DSIZE)

#define NEXT_BLKP(bp) ((char *)(bp) + GET_SIZE(((char *)(bp)-WSIZE)))
#define PREV_BLKP(bp) ((char *)(bp) - GET_SIZE(((char *)(bp)-DSIZE)))

#define PRED_PTR(bp) ((void **)(bp))
#define SUCC_PTR(bp) ((void **)((char *)(bp) + sizeof(void *)))
#define PRED(bp) (*(void **)(bp))
#define SUCC(bp) (*(void **)((char *)(bp) + sizeof(void *)))

#define OVERHEAD (2 * WSIZE)
#define MIN_BLOCK_SIZE ALIGN(OVERHEAD + 2 * sizeof(void *))

static char *heap_listp;
static void *seg_free_lists[LISTLIMIT];

static int get_list_index(size_t size);
static void *extend_heap(size_t words);
static void *coalesce(void *bp);
static void insert_free_block(void *bp, size_t size);
static void remove_free_block(void *bp);
static void *find_fit(size_t asize);
static void place(void *bp, size_t asize);
static size_t adjust_block_size(size_t size);
static int in_heap(const void *ptr);
static int aligned(const void *ptr);
static void check_block(void *bp, int verbose);

static int get_list_index(size_t size)
{
    int index = 0;
    size_t bound = MIN_BLOCK_SIZE;

    while (index < LISTLIMIT - 1 && size > bound) {
        bound <<= 1;
        ++index;
    }
    return index;
}

static size_t adjust_block_size(size_t size)
{
    size_t asize;

    if (size == 0) {
        return 0;
    }

    asize = ALIGN(size + OVERHEAD);
    if (asize < MIN_BLOCK_SIZE) {
        asize = MIN_BLOCK_SIZE;
    }
    return asize;
}

static void insert_free_block(void *bp, size_t size)
{
    int index = get_list_index(size);
    void *head = seg_free_lists[index];

    PRED(bp) = NULL;
    SUCC(bp) = head;
    if (head != NULL) {
        PRED(head) = bp;
    }
    seg_free_lists[index] = bp;
}

static void remove_free_block(void *bp)
{
    int index = get_list_index(GET_SIZE(HDRP(bp)));
    void *pred = PRED(bp);
    void *succ = SUCC(bp);

    if (pred != NULL) {
        SUCC(pred) = succ;
    } else {
        seg_free_lists[index] = succ;
    }
    if (succ != NULL) {
        PRED(succ) = pred;
    }
}

static void *extend_heap(size_t words)
{
    char *bp;
    size_t size;

    size = (words & 1) ? (words + 1) * WSIZE : words * WSIZE;
    if (size < MIN_BLOCK_SIZE) {
        size = MIN_BLOCK_SIZE;
    }

    bp = mem_sbrk((int)size);
    if ((long)bp == -1) {
        return NULL;
    }

    PUT(HDRP(bp), PACK(size, 0));
    PUT(FTRP(bp), PACK(size, 0));
    PUT(HDRP(NEXT_BLKP(bp)), PACK(0, 1));

    return coalesce(bp);
}

static void *coalesce(void *bp)
{
    size_t prev_alloc = GET_ALLOC(FTRP(PREV_BLKP(bp)));
    size_t next_alloc = GET_ALLOC(HDRP(NEXT_BLKP(bp)));
    size_t size = GET_SIZE(HDRP(bp));

    if (prev_alloc && next_alloc) {
        insert_free_block(bp, size);
        return bp;
    }

    if (prev_alloc && !next_alloc) {
        remove_free_block(NEXT_BLKP(bp));
        size += GET_SIZE(HDRP(NEXT_BLKP(bp)));
        PUT(HDRP(bp), PACK(size, 0));
        PUT(FTRP(bp), PACK(size, 0));
        insert_free_block(bp, size);
        return bp;
    }

    if (!prev_alloc && next_alloc) {
        remove_free_block(PREV_BLKP(bp));
        size += GET_SIZE(HDRP(PREV_BLKP(bp)));
        PUT(FTRP(bp), PACK(size, 0));
        PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
        bp = PREV_BLKP(bp);
        insert_free_block(bp, size);
        return bp;
    }

    remove_free_block(PREV_BLKP(bp));
    remove_free_block(NEXT_BLKP(bp));
    size += GET_SIZE(HDRP(PREV_BLKP(bp))) + GET_SIZE(HDRP(NEXT_BLKP(bp)));
    PUT(HDRP(PREV_BLKP(bp)), PACK(size, 0));
    PUT(FTRP(NEXT_BLKP(bp)), PACK(size, 0));
    bp = PREV_BLKP(bp);
    insert_free_block(bp, size);
    return bp;
}

static void *find_fit(size_t asize)
{
    int index = get_list_index(asize);

    for (; index < LISTLIMIT; ++index) {
        void *bp = seg_free_lists[index];
        while (bp != NULL) {
            if (GET_SIZE(HDRP(bp)) >= asize) {
                return bp;
            }
            bp = SUCC(bp);
        }
    }
    return NULL;
}

static void place(void *bp, size_t asize)
{
    size_t csize = GET_SIZE(HDRP(bp));
    size_t remainder = csize - asize;

    remove_free_block(bp);

    if (remainder >= MIN_BLOCK_SIZE) {
        PUT(HDRP(bp), PACK(asize, 1));
        PUT(FTRP(bp), PACK(asize, 1));

        bp = NEXT_BLKP(bp);
        PUT(HDRP(bp), PACK(remainder, 0));
        PUT(FTRP(bp), PACK(remainder, 0));
        insert_free_block(bp, remainder);
    } else {
        PUT(HDRP(bp), PACK(csize, 1));
        PUT(FTRP(bp), PACK(csize, 1));
    }
}

int mm_init(void)
{
    int index;

    for (index = 0; index < LISTLIMIT; ++index) {
        seg_free_lists[index] = NULL;
    }

    heap_listp = mem_sbrk(4 * WSIZE);
    if ((long)heap_listp == -1) {
        return -1;
    }

    PUT(heap_listp, 0);
    PUT(heap_listp + (1 * WSIZE), PACK(DSIZE, 1));
    PUT(heap_listp + (2 * WSIZE), PACK(DSIZE, 1));
    PUT(heap_listp + (3 * WSIZE), PACK(0, 1));
    heap_listp += 2 * WSIZE;

    if (extend_heap(CHUNKSIZE / WSIZE) == NULL) {
        return -1;
    }
    return 0;
}

void *malloc(size_t size)
{
    size_t asize;
    size_t extendsize;
    void *bp;

    if (heap_listp == NULL && mm_init() == -1) {
        return NULL;
    }

    if (size == 0) {
        return NULL;
    }

    asize = adjust_block_size(size);
    bp = find_fit(asize);
    if (bp != NULL) {
        place(bp, asize);
        return bp;
    }

    extendsize = MAX(asize, CHUNKSIZE);
    bp = extend_heap(extendsize / WSIZE);
    if (bp == NULL) {
        return NULL;
    }
    place(bp, asize);
    return bp;
}

void free(void *ptr)
{
    size_t size;

    if (ptr == NULL) {
        return;
    }

    size = GET_SIZE(HDRP(ptr));
    PUT(HDRP(ptr), PACK(size, 0));
    PUT(FTRP(ptr), PACK(size, 0));
    coalesce(ptr);
}

void *realloc(void *ptr, size_t size)
{
    size_t asize;
    size_t oldsize;
    size_t next_alloc;
    size_t combined;
    void *newptr;
    void *nextbp;

    if (ptr == NULL) {
        return malloc(size);
    }
    if (size == 0) {
        free(ptr);
        return NULL;
    }

    asize = adjust_block_size(size);
    oldsize = GET_SIZE(HDRP(ptr));

    if (asize <= oldsize) {
        if (oldsize - asize >= MIN_BLOCK_SIZE) {
            PUT(HDRP(ptr), PACK(asize, 1));
            PUT(FTRP(ptr), PACK(asize, 1));
            nextbp = NEXT_BLKP(ptr);
            PUT(HDRP(nextbp), PACK(oldsize - asize, 0));
            PUT(FTRP(nextbp), PACK(oldsize - asize, 0));
            coalesce(nextbp);
        }
        return ptr;
    }

    nextbp = NEXT_BLKP(ptr);
    next_alloc = GET_ALLOC(HDRP(nextbp));
    combined = oldsize;

    if (!next_alloc) {
        combined += GET_SIZE(HDRP(nextbp));
        if (combined >= asize) {
            remove_free_block(nextbp);
            PUT(HDRP(ptr), PACK(combined, 1));
            PUT(FTRP(ptr), PACK(combined, 1));
            if (combined - asize >= MIN_BLOCK_SIZE) {
                PUT(HDRP(ptr), PACK(asize, 1));
                PUT(FTRP(ptr), PACK(asize, 1));
                nextbp = NEXT_BLKP(ptr);
                PUT(HDRP(nextbp), PACK(combined - asize, 0));
                PUT(FTRP(nextbp), PACK(combined - asize, 0));
                insert_free_block(nextbp, combined - asize);
            }
            return ptr;
        }
    }

    if (GET_SIZE(HDRP(nextbp)) == 0) {
        size_t extendsize = MAX(asize - oldsize, CHUNKSIZE);
        void *brk = mem_sbrk((int)extendsize);
        if ((long)brk != -1) {
            combined = oldsize + extendsize;
            PUT(HDRP(ptr), PACK(combined, 1));
            PUT(FTRP(ptr), PACK(combined, 1));
            PUT(HDRP(NEXT_BLKP(ptr)), PACK(0, 1));
            if (combined - asize >= MIN_BLOCK_SIZE) {
                PUT(HDRP(ptr), PACK(asize, 1));
                PUT(FTRP(ptr), PACK(asize, 1));
                nextbp = NEXT_BLKP(ptr);
                PUT(HDRP(nextbp), PACK(combined - asize, 0));
                PUT(FTRP(nextbp), PACK(combined - asize, 0));
                PUT(HDRP(NEXT_BLKP(nextbp)), PACK(0, 1));
                insert_free_block(nextbp, combined - asize);
            }
            return ptr;
        }
    }

    newptr = malloc(size);
    if (newptr == NULL) {
        return NULL;
    }

    oldsize -= OVERHEAD;
    if (size < oldsize) {
        oldsize = size;
    }
    memcpy(newptr, ptr, oldsize);
    free(ptr);
    return newptr;
}

void *calloc(size_t nmemb, size_t size)
{
    size_t bytes;
    void *ptr;

    if (nmemb != 0 && size > (size_t)-1 / nmemb) {
        return NULL;
    }

    bytes = nmemb * size;
    ptr = malloc(bytes);
    if (ptr != NULL) {
        memset(ptr, 0, bytes);
    }
    return ptr;
}

static int in_heap(const void *ptr)
{
    return ptr >= mem_heap_lo() && ptr <= mem_heap_hi();
}

static int aligned(const void *ptr)
{
    return ((uintptr_t)ptr % ALIGNMENT) == 0;
}

static void check_block(void *bp, int verbose)
{
    if (!aligned(bp) && verbose) {
        printf("Error: %p is not aligned\n", bp);
    }
    if (!in_heap(bp) && verbose) {
        printf("Error: %p is outside heap\n", bp);
    }
    if (GET(HDRP(bp)) != GET(FTRP(bp)) && verbose) {
        printf("Error: header/footer mismatch at %p\n", bp);
    }
}

void mm_checkheap(int verbose)
{
    void *bp;
    int index;
    size_t free_heap = 0;
    size_t free_list = 0;

    if (heap_listp == NULL) {
        return;
    }

    if (verbose) {
        printf("Heap (%p):\n", heap_listp);
    }

    if (GET_SIZE(HDRP(heap_listp)) != DSIZE || !GET_ALLOC(HDRP(heap_listp))) {
        printf("Error: bad prologue header\n");
    }

    for (bp = heap_listp; GET_SIZE(HDRP(bp)) > 0; bp = NEXT_BLKP(bp)) {
        check_block(bp, verbose);
        if (!GET_ALLOC(HDRP(bp))) {
            ++free_heap;
            if (!GET_ALLOC(HDRP(NEXT_BLKP(bp))) && GET_SIZE(HDRP(NEXT_BLKP(bp))) > 0) {
                printf("Error: contiguous free blocks at %p\n", bp);
            }
        }
    }

    if (verbose) {
        printf("Epilogue header at %p\n", bp);
    }

    for (index = 0; index < LISTLIMIT; ++index) {
        void *node = seg_free_lists[index];
        while (node != NULL) {
            ++free_list;
            if (!in_heap(node)) {
                printf("Error: free-list pointer %p outside heap\n", node);
            }
            if (GET_ALLOC(HDRP(node))) {
                printf("Error: allocated block in free list %p\n", node);
            }
            if (PRED(node) != NULL && SUCC(PRED(node)) != node) {
                printf("Error: predecessor link mismatch at %p\n", node);
            }
            if (SUCC(node) != NULL && PRED(SUCC(node)) != node) {
                printf("Error: successor link mismatch at %p\n", node);
            }
            node = SUCC(node);
        }
    }

    if (free_heap != free_list) {
        printf("Error: free count mismatch heap=%zu list=%zu\n", free_heap, free_list);
    }
}
