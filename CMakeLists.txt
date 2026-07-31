cmake_minimum_required(VERSION 3.10)
project(problem_029_malloc_lab C)

set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)

add_compile_options(-Wall -Wextra -O2 -g -DDRIVER)

add_executable(code
    mdriver.c
    mm.c
    memlib.c
    fsecs.c
    fcyc.c
    clock.c
    ftimer.c
    driverlib.c
)
