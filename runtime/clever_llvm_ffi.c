// In-process `opt` + `llc` through the C API of libLLVM, loaded with dlopen: the compiler has no
// link-time dependency on LLVM, and `Clever/Cli/LLVM.lean` runs the tools where there is no library.
// The Lean toolchain ships no system or LLVM headers, so what is used is declared here.
#include <lean/lean.h>

extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
extern char *strstr(const char *, const char *);
#define RTLD_NOW 2

typedef void *Ref;
typedef void (*DiagHandler)(Ref, void *);

#define API(X) \
    X(void, LLVMGetVersion, (unsigned *, unsigned *, unsigned *)) \
    X(Ref, LLVMContextCreate, (void)) \
    X(void, LLVMContextDispose, (Ref)) \
    X(void, LLVMContextSetDiagnosticHandler, (Ref, DiagHandler, void *)) \
    X(char *, LLVMGetDiagInfoDescription, (Ref)) \
    X(int, LLVMGetDiagInfoSeverity, (Ref)) \
    X(Ref, LLVMCreateMemoryBufferWithMemoryRangeCopy, (const char *, size_t, const char *)) \
    X(int, LLVMParseIRInContext, (Ref, Ref, Ref *, char **)) \
    X(void, LLVMDisposeModule, (Ref)) \
    X(void, LLVMDisposeMessage, (char *)) \
    X(int, LLVMGetTargetFromTriple, (const char *, Ref *, char **)) \
    X(Ref, LLVMCreateTargetMachine, (Ref, const char *, const char *, const char *, int, int, int)) \
    X(void, LLVMDisposeTargetMachine, (Ref)) \
    X(Ref, LLVMCreatePassBuilderOptions, (void)) \
    X(void, LLVMDisposePassBuilderOptions, (Ref)) \
    X(Ref, LLVMRunPasses, (Ref, const char *, Ref, Ref)) \
    X(char *, LLVMGetErrorMessage, (Ref)) \
    X(void, LLVMDisposeErrorMessage, (char *)) \
    X(int, LLVMTargetMachineEmitToFile, (Ref, Ref, const char *, int, char **)) \
    X(Ref, LLVMGetFirstFunction, (Ref)) \
    X(Ref, LLVMGetNextFunction, (Ref)) \
    X(Ref, LLVMGetFirstGlobal, (Ref)) \
    X(Ref, LLVMGetNextGlobal, (Ref)) \
    X(int, LLVMIsDeclaration, (Ref)) \
    X(int, LLVMIsThreadLocal, (Ref)) \
    X(int, LLVMIsGlobalConstant, (Ref)) \
    X(int, LLVMIsNull, (Ref)) \
    X(int, LLVMIsConstantString, (Ref)) \
    X(Ref, LLVMGetInitializer, (Ref)) \
    X(int, LLVMGetLinkage, (Ref)) \
    X(const char *, LLVMGetSection, (Ref)) \
    X(void, LLVMSetSection, (Ref, const char *)) \
    X(const char *, LLVMGetValueName2, (Ref, size_t *))

#define DECL(r, n, a) static r (*p##n) a;
API(DECL)

// 0: not tried, 1: a thread is loading, 2: loaded, 3: unusable
static int state;
static unsigned major;

static void initTarget(void *lib, const char *arch) {
    static const char *parts[] = { "TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser" };
    for (int i = 0; i < 5; i++) {
        char name[64];
        __builtin_snprintf(name, sizeof name, "LLVMInitialize%s%s", arch, parts[i]);
        void (*init)(void) = (void (*)(void))dlsym(lib, name);
        if (init) init();
    }
}

static int load(const char *path) {
    void *lib = dlopen(path, RTLD_NOW);
    if (!lib) return 0;
#define LOAD(r, n, a) if (!(p##n = (r (*) a)dlsym(lib, #n))) return 0;
    API(LOAD)
    unsigned minor, patch;
    pLLVMGetVersion(&major, &minor, &patch);
    initTarget(lib, "AArch64");
    initTarget(lib, "X86");
    initTarget(lib, "WebAssembly");
    return 1;
}

// The library at `path`, once per process (the first path asked for): its major version, or 0.
uint32_t clever_llvm_load(b_lean_obj_arg path) {
    int expected = 0;
    if (__atomic_compare_exchange_n(&state, &expected, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
        __atomic_store_n(&state, load(lean_string_cstr(path)) ? 2 : 3, __ATOMIC_RELEASE);
    while (__atomic_load_n(&state, __ATOMIC_ACQUIRE) == 1) {}
    return state == 2 ? major : 0;
}

struct diag { char text[1024]; };

// The default handler of a context ends the process on an error: keep the text instead.
static void onDiag(Ref info, void *data) {
    struct diag *d = data;
    if (pLLVMGetDiagInfoSeverity(info) != 0) return;  // 0 is LLVMDSError
    char *s = pLLVMGetDiagInfoDescription(info);
    if (!d->text[0]) __builtin_snprintf(d->text, sizeof d->text, "%s", s);
    pLLVMDisposeMessage(s);
}

// `-function-sections -data-sections` of `llc`, which the C API has no option for: on ELF, a
// section for each definition, so that the linker can leave out what nothing reaches. (Mach-O
// objects are divided by symbol as they are.) What is left alone, such as a constant that holds
// addresses, stays in the section LLVM chooses.
static void section(Ref v, const char *prefix) {
    const char *old = pLLVMGetSection(v);
    size_t n = 0, k = __builtin_strlen(prefix);
    const char *name = pLLVMGetValueName2(v, &n);
    if ((old && *old) || n == 0 || (n > 5 && !__builtin_memcmp(name, "llvm.", 5))) return;
    char small[256], *buf = k + n < sizeof small ? small : __builtin_malloc(k + n + 1);
    if (!buf) return;
    __builtin_memcpy(buf, prefix, k);
    __builtin_memcpy(buf + k, name, n);
    buf[k + n] = 0;
    pLLVMSetSection(v, buf);
    if (buf != small) __builtin_free(buf);
}

static void sections(Ref mod) {
    enum { AvailableExternally = 1 };
    for (Ref f = pLLVMGetFirstFunction(mod); f; f = pLLVMGetNextFunction(f))
        if (!pLLVMIsDeclaration(f) && pLLVMGetLinkage(f) != AvailableExternally) section(f, ".text.");
    for (Ref g = pLLVMGetFirstGlobal(mod); g; g = pLLVMGetNextGlobal(g)) {
        if (pLLVMIsDeclaration(g) || pLLVMGetLinkage(g) == AvailableExternally) continue;
        Ref init = pLLVMGetInitializer(g);
        int zero = pLLVMIsNull(init);
        if (pLLVMIsGlobalConstant(g)) { if (zero || pLLVMIsConstantString(init)) section(g, ".rodata."); }
        else if (zero) section(g, pLLVMIsThreadLocal(g) ? ".tbss." : ".bss.");
    }
}

// Parse the module `ir`, run `passes` over it (none when empty) and write an object file to `out`.
// The result is the error, empty on success. Every call has its own context: calls run in parallel.
lean_obj_res clever_llvm_compile(b_lean_obj_arg ir, b_lean_obj_arg out, b_lean_obj_arg triple,
        b_lean_obj_arg cpu, b_lean_obj_arg features, b_lean_obj_arg passes, uint32_t level) {
    if (__atomic_load_n(&state, __ATOMIC_ACQUIRE) != 2) return lean_mk_string("libLLVM is not loaded");
    struct diag d;
    d.text[0] = 0;
    char *msg = 0;
    Ref ctx = pLLVMContextCreate(), mod = 0, tm = 0, target = 0;
    pLLVMContextSetDiagnosticHandler(ctx, onDiag, &d);
    // (the parser takes ownership of the buffer)
    Ref buf = pLLVMCreateMemoryBufferWithMemoryRangeCopy(lean_string_cstr(ir), lean_string_size(ir) - 1, "module");
    if (pLLVMParseIRInContext(ctx, buf, &mod, &msg)) goto done;
    if (pLLVMGetTargetFromTriple(lean_string_cstr(triple), &target, &msg)) goto done;
    // relocation model 2: PIC; code model 0: default
    tm = pLLVMCreateTargetMachine(target, lean_string_cstr(triple), lean_string_cstr(cpu),
        lean_string_cstr(features), (int)level, 2, 0);
    if (!tm) { __builtin_snprintf(d.text, sizeof d.text, "no target machine for %s", lean_string_cstr(triple)); goto done; }
    if (lean_string_size(passes) > 1) {
        Ref opts = pLLVMCreatePassBuilderOptions();
        Ref err = pLLVMRunPasses(mod, lean_string_cstr(passes), tm, opts);
        pLLVMDisposePassBuilderOptions(opts);
        if (err) {
            char *s = pLLVMGetErrorMessage(err);
            __builtin_snprintf(d.text, sizeof d.text, "%s", s);
            pLLVMDisposeErrorMessage(s);
            goto done;
        }
    }
    if (strstr(lean_string_cstr(triple), "linux")) sections(mod);
    pLLVMTargetMachineEmitToFile(tm, mod, lean_string_cstr(out), 1 /* object */, &msg);
done:
    if (msg && !d.text[0]) __builtin_snprintf(d.text, sizeof d.text, "%s", msg);
    if (msg) pLLVMDisposeMessage(msg);
    if (tm) pLLVMDisposeTargetMachine(tm);
    if (mod) pLLVMDisposeModule(mod);
    pLLVMContextDispose(ctx);
    return lean_mk_string(d.text);
}

// ---------------------------------------------------------------------------------------------
// Files as the file system knows them, and builds answered before the Lean runtime starts.
//
// Starting Lean (its modules' initializers) takes longer than everything a build with no edit has
// to do. So a build that succeeded leaves a ticket (`Clever/Pkg/Direct.lean` writes it and says
// what is in it): the command line, and each file and directory the answer depends on with its
// identity then. `direct`, which runs before `main`, looks for the ticket of this very command.
// When everything is as the ticket says, it prints what the build printed, or becomes the program
// (`clever run --native`). In any other case it does nothing, and the compiler starts as always.

typedef unsigned long long u64;
#if defined(__APPLE__)
// (under other names: a header may declare them)
#if defined(__x86_64__)
extern int sysStat(const char *, void *) __asm("_stat$INODE64");
extern void *sysOpendir(const char *) __asm("_opendir$INODE64");
extern void *sysReaddir(void *) __asm("_readdir$INODE64");
#else
extern int sysStat(const char *, void *) __asm("_stat");
extern void *sysOpendir(const char *) __asm("_opendir");
extern void *sysReaddir(void *) __asm("_readdir");
#endif
extern int sysClosedir(void *) __asm("_closedir");
extern int sysOpen(const char *, int, ...) __asm("_open");
extern long sysRead(int, void *, size_t) __asm("_read");
extern long sysWrite(int, const void *, size_t) __asm("_write");
extern int sysClose(int) __asm("_close");
extern char *sysGetcwd(char *, size_t) __asm("_getcwd");
extern int sysExecv(const char *, char *const *) __asm("_execv");
extern long sysSysconf(int) __asm("_sysconf");
extern int sysClock(int, void *) __asm("_clock_gettime");
extern int sysFflush(void *) __asm("_fflush");
extern int sysExePath(char *, uint32_t *) __asm("__NSGetExecutablePath");
#define SYS_NPROCESSORS_ONLN 58
#define SYS_CLOEXEC 0x1000000
#define DIRENT_TYPE 20
#define DIRENT_NAME 21
#else
extern long sysSyscall(long, ...) __asm("syscall");
extern void *sysOpendir(const char *) __asm("opendir");
extern void *sysReaddir(void *) __asm("readdir");
extern int sysClosedir(void *) __asm("closedir");
extern int sysOpen(const char *, int, ...) __asm("open");
extern long sysRead(int, void *, size_t) __asm("read");
extern long sysWrite(int, const void *, size_t) __asm("write");
extern int sysClose(int) __asm("close");
extern char *sysGetcwd(char *, size_t) __asm("getcwd");
extern int sysExecv(const char *, char *const *) __asm("execv");
extern long sysSysconf(int) __asm("sysconf");
extern int sysClock(int, void *) __asm("clock_gettime");
extern int sysFflush(void *) __asm("fflush");
#define SYS_NPROCESSORS_ONLN 84
#define SYS_CLOEXEC 02000000
#define DIRENT_TYPE 18
#define DIRENT_NAME 19
#endif
extern _Noreturn void sysExit(int) __asm(
#if defined(__APPLE__)
    "_"
#endif
    "_exit");

static u64 at64(const void *p, int off) { u64 v; __builtin_memcpy(&v, (const char *)p + off, 8); return v; }
static uint32_t at32(const void *p, int off) { uint32_t v; __builtin_memcpy(&v, (const char *)p + off, 4); return v; }

enum { IDENT = 128 };

// `device.inode.size.modified.changed`, the times in nanoseconds; links are followed. The last is
// the time of the file's last status change: writing a file, or renaming another over it, always
// moves it, and no program can set it back. "-" where there is no file.
static void identity(const char *path, char out[IDENT]) {
    u64 st[32];
    u64 dev, ino, size, mtime, ctime;
#if defined(__APPLE__)
    if (sysStat(path, st) != 0) { out[0] = '-'; out[1] = 0; return; }
    dev = at32(st, 0); ino = at64(st, 8); size = at64(st, 96);
    mtime = at64(st, 48) * 1000000000u + at64(st, 56);
    ctime = at64(st, 64) * 1000000000u + at64(st, 72);
#else
    // statx(AT_FDCWD, path, 0, STATX_BASIC_STATS, st): one layout on every machine
#if defined(__x86_64__)
    long r = sysSyscall(332, -100, path, 0, 0x7ff, st);
#else
    long r = sysSyscall(291, -100, path, 0, 0x7ff, st);
#endif
    if (r != 0) { out[0] = '-'; out[1] = 0; return; }
    dev = (u64)at32(st, 136) << 32 | at32(st, 140); ino = at64(st, 32); size = at64(st, 40);
    ctime = at64(st, 96) * 1000000000u + at32(st, 104);
    mtime = at64(st, 112) * 1000000000u + at32(st, 120);
#endif
    __builtin_snprintf(out, IDENT, "%llx.%llx.%llu.%llu.%llu", dev, ino, size, mtime, ctime);
}

static u64 fnv(u64 h, const char *p, size_t n) {
    for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)p[i]) * 0x100000001b3ull;
    return h;
}

static int ends(const char *s, size_t n, const char *end) {
    size_t k = __builtin_strlen(end);
    return n >= k && !__builtin_memcmp(s + n - k, end, k);
}

// What the package loader sees in a directory, in any order: the names of its source files, its
// `clever.toml` and its `src`, and with `deep` those of all its directories. Not other files: a
// build writes its output beside the source.
static void listing(const char *path, int deep, char out[IDENT]) {
    void *d = sysOpendir(path);
    if (!d) { out[0] = '-'; out[1] = 0; return; }
    u64 sum = 0, count = 0;
    for (char *e; (e = sysReaddir(d));) {
        const char *name = e + DIRENT_NAME;
        size_t n = __builtin_strlen(name);
        int type = (uint8_t)e[DIRENT_TYPE], dir = type == 4 || type == 10 || type == 0;  // a directory, a link, unknown
        if (!(ends(name, n, ".clvr") || ends(name, n, ".clv") || !__builtin_strcmp(name, "clever.toml") ||
              !__builtin_strcmp(name, "src") || (deep && dir && name[0] != '.'))) continue;
        sum += fnv(0xcbf29ce484222325ull, name, n);
        count++;
    }
    sysClosedir(d);
    __builtin_snprintf(out, IDENT, "%llu.%llx", count, sum);
}

lean_obj_res clever_file_identity(b_lean_obj_arg path) {
    char id[IDENT];
    identity(lean_string_cstr(path), id);
    return lean_mk_string(id);
}

lean_obj_res clever_dir_listing(b_lean_obj_arg path, uint8_t deep) {
    char id[IDENT];
    listing(lean_string_cstr(path), deep, id);
    return lean_mk_string(id);
}

uint32_t clever_cpu_count(void) {
    long n = sysSysconf(SYS_NPROCESSORS_ONLN);
    return n > 0 ? (uint32_t)n : 0;
}

// The key of this command, escaped to one line, and the file its ticket is in; empty for a
// command that has none. `started`: when the process did, in nanoseconds of the file system's clock.
static char *key, *ticket;
static size_t keyLen, keyCap;
static u64 started;

static void put(const char *s, size_t n) {
    static const char hex[] = "0123456789abcdef";
    if (keyLen + 3 * n + 2 > keyCap) {
        size_t cap = 2 * (keyLen + 3 * n + 2) + 4096;
        char *p = __builtin_realloc(key, cap);
        if (!p) { keyCap = 0; keyLen = 0; key = 0; return; }
        key = p;
        keyCap = cap;
    }
    for (size_t i = 0; i < n; i++) {
        uint8_t c = (uint8_t)s[i];
        if (c > 32 && c < 127 && c != '%') key[keyLen++] = (char)c;
        else { key[keyLen++] = '%'; key[keyLen++] = hex[c >> 4]; key[keyLen++] = hex[c & 15]; }
    }
    key[keyLen++] = ' ';
    key[keyLen] = 0;
}

static const char *env(char **envp, const char *name) {
    size_t n = __builtin_strlen(name);
    for (; *envp; envp++)
        if (!__builtin_strncmp(*envp, name, n) && (*envp)[n] == '=') return *envp + n + 1;
    return 0;
}

// The next line of `*p`, ended with a 0 in place; none at the end or in a file cut short.
static char *nextLine(char **p) {
    char *s = *p, *e = __builtin_strchr(s, '\n');
    if (!e) return 0;
    *e = 0;
    *p = e + 1;
    return s;
}

// Is everything as the ticket `text` says? Its lines: `clever-direct 1`, the key, `N`, the N
// lines to print, the program to become or an empty line, `file ID PATH`, `dir ID PATH` and
// `tree ID PATH` for each dependency, `end`.
static int holds(char *text, char **print, size_t *printLen, char **program) {
    char *p = text, *l, id[IDENT];
    if (!(l = nextLine(&p)) || __builtin_strcmp(l, "clever-direct 1")) return 0;
    if (!(l = nextLine(&p)) || __builtin_strcmp(l, key)) return 0;
    if (!(l = nextLine(&p))) return 0;
    int n = 0;
    for (; *l; l++) { if (*l < '0' || *l > '9' || n > 100000) return 0; n = 10 * n + (*l - '0'); }
    *print = p;
    for (; n > 0; n--) { char *e = __builtin_strchr(p, '\n'); if (!e) return 0; p = e + 1; }
    *printLen = (size_t)(p - *print);
    if (!(*program = nextLine(&p))) return 0;
    while ((l = nextLine(&p))) {
        if (!__builtin_strcmp(l, "end")) return 1;
        char *want = __builtin_strchr(l, ' ');
        char *path = want ? __builtin_strchr(want + 1, ' ') : 0;
        if (!path) return 0;
        *want++ = 0;
        *path++ = 0;
        if (!__builtin_strcmp(l, "file")) identity(path, id);
        else if (!__builtin_strcmp(l, "dir")) listing(path, 0, id);
        else if (!__builtin_strcmp(l, "tree")) listing(path, 1, id);
        else return 0;
        if (__builtin_strcmp(id, want)) return 0;
    }
    return 0;
}

static char *slurp(const char *path) {
    int fd = sysOpen(path, SYS_CLOEXEC);
    if (fd < 0) return 0;
    size_t n = 0, cap = 65536;
    char *buf = __builtin_malloc(cap);
    while (buf) {
        long r = sysRead(fd, buf + n, cap - n - 1);
        if (r <= 0) { if (r < 0) n = 0; break; }
        n += (size_t)r;
        if (cap - n < 2) {
            char *b = __builtin_realloc(buf, cap *= 2);
            if (!b) { __builtin_free(buf); buf = 0; break; }
            buf = b;
        }
    }
    sysClose(fd);
    if (buf) buf[n] = 0;
    return buf;
}

// (dyld and glibc pass the arguments of `main` to constructors)
__attribute__((constructor)) static void direct(int argc, char **argv, char **envp) {
    u64 now[2] = {0, 0};
    sysClock(0, now);
    started = now[0] * 1000000000u + now[1];
    if (argc < 2 || !argv || !envp) return;
    int run = !__builtin_strcmp(argv[1], "run"), own = argc;
    if (run) {
        if (argc < 4 || __builtin_strcmp(argv[2], "--native")) return;
        // what follows `--` is the program's
        for (int i = 3; i < argc && own == argc; i++) if (!__builtin_strcmp(argv[i], "--")) own = i;
    } else if (!__builtin_strcmp(argv[1], "c")) {
        int exe = 0;
        for (int i = 2; i < argc; i++) exe |= !__builtin_strcmp(argv[i], "--exe");
        if (!exe) return;
    } else if (__builtin_strcmp(argv[1], "wasm") && __builtin_strcmp(argv[1], "build")) return;
    // the compiler itself, the directory, the arguments, the variables a build reads
    char path[4096], id[IDENT];
#if defined(__APPLE__)
    uint32_t size = sizeof path;
    if (sysExePath(path, &size) != 0) return;
    identity(path, id);
#else
    identity("/proc/self/exe", id);
#endif
    if (id[0] == '-') return;
    put(id, __builtin_strlen(id));
    if (!sysGetcwd(path, sizeof path)) return;
    put(path, __builtin_strlen(path));
    for (int i = 1; i < own; i++) put(argv[i], __builtin_strlen(argv[i]));
    put("", 0);
    static const char *const vars[] = {"PATH=", "HOME=", "CC=", "SDKROOT=", "DEVELOPER_DIR=", "CLEVER_"};
    for (char **e = envp; *e; e++)
        for (unsigned i = 0; i < sizeof vars / sizeof *vars; i++)
            if (!__builtin_strncmp(*e, vars[i], __builtin_strlen(vars[i]))) put(*e, __builtin_strlen(*e));
    if (!key) return;
    // `Pkg.Build.cacheRoot`
    const char *root = env(envp, "CLEVER_BUILD_CACHE"), *below = "";
    if (!root || !*root) { root = env(envp, "CLEVER_CACHE"); below = "/build"; }
    if (!root || !*root) { root = env(envp, "HOME"); below = "/.clever/build"; }
    if (!root) return;
    size_t n = __builtin_strlen(root) + 80;
    if (!(ticket = __builtin_malloc(n))) return;
    __builtin_snprintf(ticket, n, "%s%s/direct/%016llx%016llx", root, below,
        fnv(0xcbf29ce484222325ull, key, keyLen), fnv(0x84222325cbf29ce4ull, key, keyLen));
    char *text = slurp(ticket), *print, *program;
    size_t printLen;
    if (!text) return;
    if (holds(text, &print, &printLen, &program)) {
        if (*program) {
            // (`own` is the `--`, or the end: the program's name takes its place)
            char *was = argv[own - 1];
            argv[own - 1] = program;
            if (own < argc) {
                argv[own] = program;
                sysExecv(program, argv + own);
            } else sysExecv(program, argv + own - 1);
            argv[own - 1] = was;
            if (own < argc) argv[own] = "--";
        } else if (sysWrite(1, print, printLen) == (long)printLen) sysExit(0);
    }
    __builtin_free(text);
}

lean_obj_res clever_direct_key(void) { return lean_mk_string(key ? key : ""); }
lean_obj_res clever_direct_ticket(void) { return lean_mk_string(ticket ? ticket : ""); }
uint64_t clever_direct_started(void) { return started; }

// Become the program at `args[0]`; the error number if that fails.
uint32_t clever_exec(b_lean_obj_arg args) {
    size_t n = lean_array_size(args);
    char **argv = __builtin_malloc((n + 1) * sizeof *argv);
    if (!argv || n == 0) return 12;
    for (size_t i = 0; i < n; i++) argv[i] = (char *)lean_string_cstr(lean_array_get_core(args, i));
    argv[n] = 0;
    sysFflush(0);
    sysExecv(argv[0], argv);
    __builtin_free(argv);
    return 2;
}
