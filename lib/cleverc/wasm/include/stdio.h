/* cleverc on wasm32 (freestanding): output goes to the host (clever_io.c, env.host_write) */
#pragma once
#include <stddef.h>
typedef struct clv_wasm_file FILE;
extern FILE *stdout, *stderr;
int printf(const char *fmt, ...);
int fprintf(FILE *f, const char *fmt, ...);
int fflush(FILE *f);
size_t fwrite(const void *p, size_t sz, size_t n, FILE *f);
int fputc(int c, FILE *f);
