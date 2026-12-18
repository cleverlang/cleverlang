// Standalone host for testing the library without a Lean installation.
// Reads textual NatIR, leaving stdin available to the program.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

extern uint32_t nat_run(const char *, size_t, char **, uint32_t, uint32_t);

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: natir-jit FILE.natir [ARGS...]\n");
        return 2;
    }
    FILE *file = fopen(argv[1], "rb");
    if (!file) { perror(argv[1]); return 2; }
    if (fseek(file, 0, SEEK_END)) { fclose(file); return 2; }
    long n = ftell(file);
    rewind(file);
    char *ir = n >= 0 ? malloc((size_t)n + 1) : NULL;
    if (!ir || fread(ir, 1, n, file) != (size_t)n) {
        fclose(file);
        free(ir);
        return 2;
    }
    fclose(file);
    ir[n] = 0;
    int rc = nat_run(ir, argc-1, argv+1, 0, 0);
    free(ir);
    return rc;
}
