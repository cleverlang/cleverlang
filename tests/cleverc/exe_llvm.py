#!/usr/bin/env python3
"""`cleverc exe --backend=llvm`: exe_llvm.py COMPILER, from the repository root. Native programs that
do what those of --backend=nat do, the objects of an edited program that are compiled again, tickets,
cache-stats and cache-gc, libLLVM in process against the tools, and links for Linux. Needs LLVM 18
or newer."""
import concurrent.futures as cf, os, pathlib, platform, re, shutil, subprocess, sys, threading, time
c=os.path.abspath(sys.argv[1]); root=pathlib.Path('lib/cleverc/out'); W=root/f'llvm-{os.getpid()}'; W.mkdir(parents=True)
bad=[]
def check(ok,why,more=''):
    print('ok ' if ok else 'BAD',why,'' if ok else str(more)[:600],flush=True)
    if not ok: bad.append(why)
def run(*a,env=None): return subprocess.run([str(x) for x in a],capture_output=True,text=True,env=env)
class Built:
    def __init__(b,src,out,*flags,env=None):
        b.r=run(c,'exe',src,'-o',out,'--toolchain','.','--time',*flags,env=env); b.err=b.r.stderr; b.ok=b.r.returncode==0
        m=re.search(r'\[llvm\] units=(\d+) cached=(\d+) compiled=(\d+)',b.err)
        b.units,b.cached,b.compiled=map(int,m.groups()) if m else (0,0,0)
        b.same='unchanged' in b.err
def says(p,*a):
    r=run(p,*a); return r.returncode,r.stdout,r.stderr
# 40 functions, literals, an allocation, a mutually recursive pair, tasks
def source(tweak=None,lit='tail',extra='',first='step0'):
    fs=''.join(f'''partial fun step{k}(xs: &mut Buf<U64>,n: U64): U64 {{
  var s = {k}u64
  for (j in 0u64 until n) {{ xs.push(j *% {k+3}); s = s *% 31 +% xs[j] }}
  {'s = s +% 1' if tweak==k else ''}
  if (n > 3) {{ s = s +% step{(k*7+1)%40}(xs,n/2) }}
  s
}}
''' for k in range(40))
    return fs+extra+f'''partial fun even(n: U64): Bool = if (n == 0) true else odd(n-1)
partial fun odd(n: U64): Bool = if (n == 0) false else even(n-1)
suspend fun work(k: U64): U64 {{ var xs = Buf<U64>(); step3(xs,k) }}
suspend fun main(io: Io): U8 {{
  val (out,err,inp,fs,clock,rng,net,args) = io
  var xs = Buf<U64>()
  out.println("${{{first}(xs,40)}} ${{even(101)}}".utf8)
  scope {{
    val a = spawn {{ work(9) }}
    val b = spawn {{ work(12) }}
    out.println("${{a.await()}} ${{b.await()}}".utf8)
  }}
  for (j in 0u64 until args.len()) {{ out.println(args.bytes(j)) }}
  err.println(b"{lit}")
  7
}}
'''
def parity():
    d=W/'parity'; d.mkdir(); src=d/'p.clvr'; src.write_text(source())
    n=Built(src,d/'nat','--cache',d/'c'); want=says(d/'nat','a','b c'); check(n.ok and want[0]==7,'nat reference',n.err)
    kinds=[('-O0',),('--dev',),('-O2',),('-O3',),('-O0','--cgu','9'),('--dev','--cgu','9'),('-O2','--cgu','9'),('-O2','--cgu','2'),('-O3','--cgu','200')]
    def one(k):
        i,f=k; b=Built(src,d/f'x{i}','--backend=llvm','--jobs','4',*f); got=says(d/f'x{i}','a','b c') if b.ok else b.err
        check(b.ok and got==want,'same behaviour '+' '.join(f),got)
        return b
    with cf.ThreadPoolExecutor(3) as ex: bs=list(ex.map(one,enumerate(kinds)))
    check(bs[2].units==1 and bs[6].units==9 and 2<bs[8].units<200,'units',[b.units for b in bs])
    check(not [x for x in d.iterdir() if '.tmp' in x.name],'nothing left beside the output',list(d.iterdir()))
def edits():
    d=W/'edits'; d.mkdir(); src=d/'p.clvr'; cache=d/'c'; out=d/'p'
    def build(why,text=None,most=None,flags=('--dev','--cgu','17')):
        if text is not None: src.write_text(text)
        time.sleep(.06); b=Built(src,out,'--backend=llvm','--cache',cache,*flags)
        check(b.ok and (b.same if most==0 else not b.same and (most is None or 1<=b.compiled<=most)),f'{why}: compiled {b.compiled} of {b.units}',b.err)
        return b
    b=build('first',source()); check(b.compiled==b.units,'all compiled'); first=out.read_bytes()
    build('unchanged',most=0); os.utime(src); build('touched',most=0)
    # what --backend=nat makes of the same source: an object that is out of date would show
    def right(why): n=Built(src,d/'nat','--dev'); check(n.ok and says(out,'a')==says(d/'nat','a'),why,says(out,'a'))
    old=says(out); build('body edit',source(tweak=8),1); check(says(out)!=old,'other output'); right('output of the body edit')
    build('literal edit',source(lit='other literal'),1); check(says(out)[2]=='other literal\n','new literal')
    # a new function, first in the file: its unit and its caller's; nothing else is renamed
    build('function added',source(lit='other literal',extra='partial fun fresh(xs: &mut Buf<U64>,n: U64): U64 = step0(xs,n+1)\n',first='fresh'),2); right('output with the new function')
    b=build('back',source()); check(b.compiled==0 and out.read_bytes()==first,'back: every object cached, the same file')
    clean=d/'clean'; clean.mkdir(); x=Built(src,clean/'p','--backend=llvm','--jobs','1','--dev','--cgu','17')
    check(x.ok and (clean/'p').read_bytes()==first,'the same file without a cache and with one job',x.err)
    build('other level',most=17,flags=('-O2','--cgu','17'))
    # what the edits left in the cache: the keys tell all of it apart
    for why,text in (('signature',lambda s: s.replace('step9(xs: &mut Buf<U64>,n: U64)','step9(xs: &mut Buf<U64>,n: U64,m: U64)').replace('step9(xs,n/2)','step9(xs,n/2,n)')),
                     ('recursion',lambda s: s.replace('= if (n == 0) true else odd(n-1)','= n % 2 == 0')),('lines',lambda s: '\n// moved\n'+s)):
        src.write_text(text(source()))
        for f in (('--dev','--cgu','17'),('-O2','--cgu','17'),('-O2','--cgu','1')):
            b=Built(src,out,'--backend=llvm','--cache',cache,*f); x=Built(src,clean/'p','--backend=llvm',*f)
            check(b.ok and x.ok and out.read_bytes()==(clean/'p').read_bytes(),f'{why} edit {" ".join(f)}: the same file without a cache',b.err)
    # cleverlibc is kept as Flow: read back it gives the same objects; damaged, or of other sources, it is made again
    build('back again',source()); kept=lambda: list(cache.glob('rt-llvm-*.bin')); check(len(kept())==1,'one runtime for all edits',kept())
    def again(why,*flags):
        for f in cache.glob('llvm-*.o'): f.unlink()
        for f in cache.glob('ticket-*'): f.unlink()
        b=Built(src,out,'--backend=llvm','--cache',cache,'--dev','--cgu','17',*flags); check(b.ok and b.compiled==b.units and out.read_bytes()==first,why,b.err)
    again('objects from the kept runtime'); good=kept()[0].read_bytes()
    kept()[0].write_bytes(good[:5000]+b'?'+good[5001:]); again('a damaged runtime'); check(kept()[0].read_bytes()==good,'the runtime repaired')
    tc=d/'tc'; shutil.copytree('Clever/Prelude',tc/'Clever/Prelude'); shutil.copytree('lib/std',tc/'lib/std',ignore=shutil.ignore_patterns('out'))
    f=tc/'lib/std/src/sys/cleverlibc/mem.clvr'; f.write_text(f.read_text()+'\n// edited\n')
    again('a toolchain with other sources','--toolchain',tc); check(len(kept())==2,'another runtime',kept())
    # accounting
    st=lambda *a: dict((k,int(v)) for k,v in re.findall(r'(\S+)=(\d+)',run(c,*a).stdout))
    size=lambda g: sum(f.stat().st_size for f in cache.glob(g))
    s=st('cache-stats',cache)
    check(s.get('llvm')==size('llvm-*.o')>0 and s.get('runtime')==size('rt-llvm-*.bin')>0 and s.get('flow')==size('f-*.bin')>0 and s['total']==sum(v for k,v in s.items() if k!='total'),'cache-stats',s)
    (cache/'llvm-notes.o').write_text('mine'); (cache/'f-x.bin').write_text('mine')
    g=st('cache-gc',cache,'--max-mb','0')
    check(g.get('total')==0 and not list(cache.glob('llvm-'+'?'*32+'.o')) and not kept() and (cache/'llvm-notes.o').exists() and (cache/'f-x.bin').exists(),'cache-gc',g)
    b=build('after cache-gc',flags=('--dev','--cgu','17')); check(b.compiled==b.units and out.read_bytes()==first,'after cache-gc: compiled again, the same file')
def errors():
    d=W/'errors'; d.mkdir(); src=d/'p.clvr'; src.write_text('fun main(io: Io) { io.out.println(b"x") }\n')
    b=Built(src,pathlib.Path('/tmp')/f'cleverc-llvm-{os.getpid()}','--backend=llvm','--dev'); check(not b.ok and not os.path.exists(f'/tmp/cleverc-llvm-{os.getpid()}'),'no output outside the working directory',b.err)
    lld=shutil.which('ld.lld',path=os.environ['PATH']+':/opt/homebrew/opt/lld/bin:/opt/homebrew/opt/llvm/bin:/usr/local/opt/llvm/bin')
    if not lld: print('skip: no ld.lld'); return
    # tools that fail; an object that goes away before the link (as with a cache-gc then)
    shim=d/'bin'; shim.mkdir(); env=dict(os.environ,PATH=f'{shim.resolve()}:'+os.environ['PATH'])
    def tool(name,text): (shim/name).write_text('#!/bin/sh\n'+text); (shim/name).chmod(0o755)
    tool('llc','echo broken llc >&2; exit 3\n')
    b=Built(src,d/'o','--backend=llvm','--dev','--cache',d/'c',env=env); check(not b.ok and 'broken llc' in b.err and not (d/'o').exists() and not list((d/'c').glob('llvm-*')),'a failing tool',b.err)
    (shim/'llc').unlink()
    tool('ld.lld',f'if [ ! -f {shim.resolve()}/once ]; then : > {shim.resolve()}/once; rm -f {(d/"c").resolve()}/llvm-*.o; fi\nexec {lld} "$@"\n')
    b=Built(src,d/'o','--backend=llvm','--dev','--cache',d/'c','--platform','linux-arm64',env=env); check(b.ok and (d/'o').read_bytes()[:4]==b'\x7fELF','an object evicted during the build',b.err)
    check(not [x for x in d.iterdir() if '.tmp' in x.name],'nothing left after errors')
# libLLVM in the compiler's process against `opt` and `llc`: who compiled, the files on the way, the
# program, and the tools in place of a library that does not load
def inside():
    d=W/'inside'; d.mkdir(); src=d/'p.clvr'; src.write_text(source())
    tools=dict(os.environ,CLEVER_LLVM_INPROC='0'); junk=d/'junk.dylib'; junk.write_text('no library')
    def one(name,flags,env):
        o=d/name/'p'; o.parent.mkdir(); seen=set(); done=threading.Event()
        def look():
            while not done.is_set():
                seen.update(f.suffix for f in o.parent.glob('p.tmp*/*')); time.sleep(.001)
        t=threading.Thread(target=look); t.start(); b=Built(src,o,'--backend=llvm','--cgu','17',*flags,env=env); done.set(); t.join()
        return b,(re.search(r' by=(\w+)',b.err) or [0,''])[1],seen&{'.ll','.bc'},says(o,'a') if b.ok else b.err
    llc=shutil.which('llc',path=os.environ['PATH']+':/opt/homebrew/opt/llvm/bin:/usr/local/opt/llvm/bin')
    lib=platform.system()=='Darwin' and llc and (pathlib.Path(llc).resolve().parent.parent/'lib/libLLVM.dylib').exists()
    for f in ('--dev','-O2'):
        want=one('tools'+f,(f,),tools); check(want[0].ok and want[1]=='tools' and '.ll' in want[2],f'opt and llc {f}',want[1:3])
        if lib:
            got=one('inside'+f,(f,),None); check(got[0].ok and got[1]=='libLLVM' and not got[2] and got[3]==want[3],f'libLLVM in this process {f}: no .ll or .bc',got[1:])
        got=one('junk'+f,(f,),dict(os.environ,CLEVER_LIBLLVM=str(junk.resolve()))); check(got[0].ok and got[1]=='tools' and got[3]==want[3],f'a library that does not load {f}: the tools',got[1:])
def linux():
    d=W/'linux'; d.mkdir(); src=d/'p.clvr'; src.write_text(source())
    if not shutil.which('ld.lld',path=os.environ['PATH']+':/opt/homebrew/opt/lld/bin:/opt/homebrew/opt/llvm/bin:/usr/local/opt/llvm/bin'): print('skip: no ld.lld'); return
    docker=platform.system()=='Darwin' and shutil.which('docker') and run('docker','image','inspect','alpine').returncode==0
    for arch,machine in (('arm64',183),('x86_64',62)):
        for f in (('--dev','--cgu','9'),('-O3',)):
            o=d/f'{arch}{f[0]}'; b=Built(src,o,'--backend=llvm','--platform','linux-'+arch,*f)
            check(b.ok and o.read_bytes()[18]==machine,f'links for linux-{arch} '+' '.join(f),b.err)
            here=platform.system()=='Linux' and platform.machine() in ((arch,'aarch64') if arch=='arm64' else (arch,))
            if b.ok and (here or docker):
                r=run(o) if here else run('docker','run','--rm','--platform','linux/'+('arm64' if arch=='arm64' else 'amd64'),'-v',f'{d.resolve()}:/w:ro','alpine','/w/'+o.name)
                check(r.returncode==7 and r.stderr=='tail\n',f'runs on linux-{arch} '+' '.join(f),r)
            elif b.ok: print('skip: cannot run linux-'+arch)
parts=[parity,edits,errors,inside,linux]
with cf.ThreadPoolExecutor(5) as ex:
    for f in [ex.submit(p) for p in parts]:
        e=f.exception()
        if e: check(False,'exception',repr(e))
if not bad: shutil.rmtree(W)
print('exe_llvm:',f'{len(bad)} failed: {bad} (files in {W})' if bad else 'all passed'); sys.exit(bool(bad))
