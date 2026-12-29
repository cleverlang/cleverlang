#pragma once
#include <stddef.h>
__attribute__((noreturn)) void exit(int code);
__attribute__((noreturn)) void abort(void);
char *getenv(const char *name);
