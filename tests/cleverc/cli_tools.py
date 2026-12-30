#!/usr/bin/env python3
"""`cleverc fmt`, `check --effects`, `hash` and `script`: cli_tools.py COMPILER, from the repository
root. What each prints is compared with the Lean `clever`, on the sources of this repository and on
scripts written here, and with answers written here, which need no Lean.

The Lean `clever` is $CLEVER, else .lake/build/bin/clever, else that of another worktree whose
Clever/ and Main.lean are the same as here. Without one the comparisons are left out, and the last
line says so; with --lean that is an error."""
import concurrent.futures as cf, os, pathlib, shutil, stat, subprocess, sys, time
sys.path.insert(0,'tests/fmt')
from perturb import perturb
c=os.path.abspath(sys.argv[1]); W=pathlib.Path('lib/cleverc/out')/f'tools-{os.getpid()}'; W.mkdir(parents=True)
os.environ['CLEVER_ENGINE']='nat'  # nothing goes to Lean behind our back
CACHE=str(W/'cache'); JOBS=max(2,min(8,(os.cpu_count() or 2)//3)); bad=[]
def check(ok,why,more=''):
    print('ok ' if ok else 'BAD',why,'' if ok else str(more)[:900],flush=True)
    if not ok: bad.append(why)
def run(*a,inp=b'',env=None,cwd=None):
    r=subprocess.run([str(x) for x in a],capture_output=True,input=inp,env=env,cwd=cwd); return r.returncode,r.stdout,r.stderr
def git(*a):
    r=subprocess.run(['git',*a],capture_output=True,text=True); return r.stdout if r.returncode==0 else None
def lean():
    for p in (os.environ.get('CLEVER'),'.lake/build/bin/clever'):
        if p and os.access(p,os.X_OK): return os.path.abspath(p)
    for l in (git('worktree','list','--porcelain') or '').splitlines():
        if not l.startswith('worktree '): continue
        w=l[9:]; p=w+'/.lake/build/bin/clever'; h=git('-C',w,'rev-parse','HEAD') if os.access(p,os.X_OK) else None
        if h and git('-C',w,'status','--porcelain','--','Clever','Main.lean')=='' and git('diff','--quiet',h.strip(),'HEAD','--','Clever','Main.lean') is not None: return p
L=lean()
def each(f,xs):
    with cf.ThreadPoolExecutor(JOBS) as ex: return list(ex.map(f,xs))
def files(*pats): return [f for f in (git('ls-files',*pats) or '').splitlines() if os.path.isfile(f)]
def batches(xs,n): return [xs[i:i+n] for i in range(0,len(xs),n)]

# ---- fmt ----
UGLY='''fun  f( a:U64,b :U64 ):U64{
      val x=a+b   // sum
  if(x>3){return x*2}
 x
}
'''
def fmt():
    d=W/'fmt'; d.mkdir(); p=d/'a.clvr'; p.write_text(UGLY); p.chmod(0o640)
    rc,out,err=run(c,'fmt','--stdout',p); check(rc==0 and p.read_text()==UGLY and out.decode()!=UGLY,'fmt --stdout writes no file',(rc,out,err))
    r=run(c,'fmt','--check',p); check(r==(1,f'{p}: not formatted\n'.encode(),b'') and p.read_text()==UGLY,'fmt --check names the file',r)
    r=run(c,'fmt',p); check(r==(0,b'',b'') and p.read_bytes()==out,'fmt writes the file',r)
    check(stat.S_IMODE(p.stat().st_mode)==0o640 and os.listdir(d)==['a.clvr'],'fmt keeps the mode and leaves nothing beside it',os.listdir(d))
    r=run(c,'fmt','--check',p); check(r==(0,b'',b''),'fmt --check of a formatted file',r)
    t=p.stat().st_mtime_ns; run(c,'fmt',p); check(p.stat().st_mtime_ns==t,'fmt does not write a formatted file')
    q=d/'link.clvr'; q.symlink_to('b.clvr'); (d/'b.clvr').write_text(UGLY); run(c,'fmt',q)
    check(q.is_symlink() and (d/'b.clvr').read_bytes()==out,'fmt writes what a link names')
    r=run(c,'fmt'); check(r[0]==2 and b'usage' in r[2],'fmt without a file',r)
    r=run(c,'fmt',d/'none.clvr'); check(r[0]==2 and b'cannot read' in r[2],'fmt of a missing file',r)
    (d/'bad.clvr').write_text('fun f(): Bytes = b"abc\n'); r=run(c,'fmt',d/'bad.clvr'); check(r[0]==1 and b'bad.clvr:1:' in r[2] and (d/'bad.clvr').read_text()=='fun f(): Bytes = b"abc\n','fmt leaves what it cannot read',r)
def fmt_cases():
    ins=sorted(pathlib.Path('tests/fmt/cases').glob('*.in.clvr'))
    def one(i):
        o=pathlib.Path(str(i).replace('.in.','.out.')); a=run(c,'fmt','--stdout',i); b=run(c,'fmt','--check',o)
        return a[1]==o.read_bytes() and a[0]==0 and b[0]==0
    got=each(one,ins); check(ins and all(got),f'fmt: {len(ins)} golden cases',[str(i) for i,g in zip(ins,got) if not g])
def fmt_parity():
    fs=files('*.clvr','*.clvs','*.clv')
    def one(b): return run(L,'fmt','--stdout',*b)==run(c,'fmt','--stdout',*b)
    bs=batches(fs,40); got=each(one,bs); check(all(got),f'fmt --stdout: {len(fs)} files as Lean',[b[0] for b,g in zip(bs,got) if not g])
    r=run(L,'fmt','--check',*fs),run(c,'fmt','--check',*fs); check(r[0]==r[1],f'fmt --check: {len(fs)} files as Lean',r)
def fmt_again():
    # not every source here is formatted; the ones that do not lex are left out
    skip=set(open('tests/fmt/unlexable.txt').read().split())
    fs=[f for f in files('*.clvr','*.clvs') if f not in skip and not f.startswith(('tests/fmt/cases/','lib/cleverc/tests/strict/err_'))]
    d=W/'again'; d.mkdir(); once=[]
    for k,f in enumerate(fs): once.append(d/f'{k}.clvr'); once[-1].write_bytes(open(f,'rb').read())
    each(lambda b: run(c,'fmt',*b),batches(once,40))
    r=run(c,'fmt','--check',*once); check(r==(0,b'',b''),f'fmt(fmt(x)) == fmt(x): {len(fs)} files',[l for l in (r[1]+r[2]).decode().splitlines()][:9])
    some=[k for k,f in enumerate(fs) if f.startswith(('lib/nat/src/','lib/std/')) or k%6==0]; ps=[]
    for k in some: p=d/f'p{k}.clvr'; p.write_text(perturb(once[k].read_text(),k%5)); ps.append(p)
    each(lambda b: run(c,'fmt',*b),batches(ps,40))
    diff=[fs[k] for k,p in zip(some,ps) if p.read_bytes()!=once[k].read_bytes()]
    check(not diff,f'fmt(perturb(fmt(x))) == fmt(x): {len(some)} files',diff)

# ---- check --effects, hash ----
CAPS='''data Count(val n: U64)
fun Count.get(&this): U64 = this.n
fun Count.put(&mut this, x: U64) { this = Count(x) }

cap class Counter models Count {
  extern fun get(&this): U64
  extern fun put(&mut this, x: U64)
}

fun plain(a: U64): U64 = a & 1
fun checked(a: U64, b: U64): U64 = a + b
fun bump(c: &mut Counter): U64 {
  val n = c.get()
  c.put(n +% 1)
  n
}
export fun twice(c: &mut Counter): U64 = bump(c) +% bump(c)
partial fun spin(n: U64): U64 = if (n == 7) n else spin(n *% 3)
'''
EFFECTS=['fun plain: {}','fun checked: {abort}','fun bump: {cap:Counter}','fun twice: {cap:Counter}','partial fun spin: {partial}']
def effects():
    d=W/'eff'; d.mkdir(); p=d/'caps.clvr'; p.write_text(CAPS)
    rc,out,err=run(c,'check','--effects',p,'--cache',CACHE); ls=out.decode().splitlines()
    check(rc==0 and all(x in ls for x in EFFECTS),'check --effects of a cap class',(rc,out,err))
    check(run(c,'check',p,'--effects','--cache',CACHE)[1]==out,'check F --effects')
    (d/'e.clvr').write_text('fun f(): U64 = nope\n'); r=run(c,'check','--effects',d/'e.clvr','--cache',CACHE)
    check(r[0]==1 and b'e.clvr:1:16: ' in r[2] and not r[1],'check --effects of a wrong program',r)
    r=run(c,'check','--effects'); check(r[0]==2 and b'usage' in r[2],'check --effects without a file',r)
def hashes():
    d=W/'hash'; d.mkdir()
    def of(name,s):
        (d/name).write_text(s); rc,out,err=run(c,'hash',d/name,'--cache',CACHE); check(rc==0,f'hash {name}',err)
        return {l.split()[0]:l.split()[1:] for l in out.decode().splitlines()}
    a=of('a.clvr','fun f(a: U64): U64 = a +% 1\nfun g(a: U64): U64 = f(a) *% 2\nfun h(a: U64): U64 = a\n')
    b=of('b.clvr','// moved\n\nfun h(z: U64): U64 = z\nfun g(b: U64): U64 = f(b) *% 2\nfun f(x: U64): U64 = x +% 1\n')
    e=of('e.clvr','fun f(a: U64): U64 = a +% 2\nfun g(a: U64): U64 = f(a) *% 2\nfun h(a: U64): U64 = a\n')
    check(sorted(a)==['f','g','h'] and all(len(v)==3 and v[0].startswith('sha256:') and len(v[0])==71 and v[1]=='spec' for v in a.values()),'hash: the lines',a)
    check(a==b,'hash: places and names of locals do not matter',(a,b))
    check(a['f'][0]!=e['f'][0] and a['g'][0]!=e['g'][0] and a['h']==e['h'],'hash: an edit reaches the callers and nothing else',(a,e))
    r=run(c,'hash'); check(r[0]==2 and b'usage' in r[2],'hash without a file',r)
CAPFILES=['tests/caps/requires_cap.clvr','tests/tools/cases/gate_caps.clvr','tests/io/ledger.clvr','tests/cases/eff_storage.clvr','tests/cases/eff_stf.clvr','tests/cases/eff_moves.clvr','tests/domains/futex.clvr','tests/domains/scale.clvr','tests/domains/trap_recover.clvr']
# compile-time evaluation of these takes cleverc many seconds, whatever the command
SLOW=('bn254','comptime_table')
def core_parity(cmd):
    d=W/('p'+cmd[0]); d.mkdir(); (d/'caps.clvr').write_text(CAPS)
    ok=[f for f in files('tests/cases/*.clvr') if '/err_' not in f and not any(s in f for s in SLOW)]
    errs=[f for f in files('tests/cases/err_*.clvr') if 'diverge' not in f and 'budget' not in f]
    fs=[str(d/'caps.clvr')]+CAPFILES+ok[(len(cmd)-1)::4]
    def one(f): return run(L,*cmd,f),run(c,*cmd,f,'--cache',CACHE,'--jobs','2')
    got=each(one,fs); name='cleverc '+' '.join(cmd)
    check(all(a==b for a,b in got),f'{name}: {len(fs)} files as Lean',[(f,a[0],b[0],b[2][:200]) for f,(a,b) in zip(fs,got) if a!=b])
    if len(cmd)>1: check(b'cap:' in got[0][0][1],'Lean audits the cap class too',got[0][0])
    # the text of some errors differs; what is refused does not
    es=errs[::12]; got=each(one,es); check(all(a[0]==b[0] and a[1]==b[1] for a,b in got),f'{name}: refuses {len(es)} programs as Lean does',[(f,a[0],b[0]) for f,(a,b) in zip(es,got) if (a[0],a[1])!=(b[0],b[1])])

# ---- script ----
# name: source, status, standard output, standard error of `script`; and of `script --native` if other
S={
 'sum':('var b = 0\nfor (i in 0 until 5) { b = b + i }\nb\n',0,'10\n',''),
 'unit':('val x = 3\n',0,'()\n',''),
 'u128':('val x: U128 = 340282366920938463463374607431768211455u128\nx\n',0,'340282366920938463463374607431768211455\n',''),
 'i128':('val x: I128 = -170141183460469231731687303715884105727i128\nx - 1i128\n',0,'-170141183460469231731687303715884105728\n',''),
 'i8':('val x: I8 = -128i8\nx + 3i8\n',0,'-125\n',''),
 'share':('var b = Bytes()\nb.push(1u8)\nval c = b\nb.push(2u8)\nc.len * 10 + b.len\n',0,'12\n',''),
 'main':('fun main(): U64 = 7\n',0,'7\n',''),
 'trap':('val x: U8 = 255u8\nx + 1u8\n',3,'trap: overflow\n','','trap\n'),
 'oob':('val a = Bytes()\na[3]\n',3,'trap: index out of bounds\n','','trap\n'),
 'io':('io.out.println(b"hi")\nio.err.println(b"no")\n',0,'hi\n','no\n'),
 'status':('io.out.println(b"hi")\n9u8\n',9,'hi\n',''),
 'args':('for (i in 0 until io.args.len()) { io.out.println(io.args.bytes(i)) }\n',0,'a b\n$c"\n',''),
 'input':('var b = Bytes.zeros(5)\nval n = io.inp.read(b)\nio.out.printU64(n)\nio.out.println(b)\n',0,'5\nhello\n',''),
}
# results that --native refuses
R={
 'array':('val x: Array<U64, 2> = [1u64, 2u64]\nx\n','[1, 2]\n'),
 'nested':('val a: Array<Array<U8, 2>, 2> = [[1, 2], [3, 4]]\na\n','[[1, 2], [3, 4]]\n'),
 'tuple':('(1, true)\n','(1, true)\n'),
 'record':('data P(val a: U64, val b: I8, val c: F32)\nP(1, -2i8, 2.5f32)\n','P(1, -2, f32:0x40200000)\n'),
 'enum':('enum E { A, B(val x: U8) }\nval x: Array<E, 2> = [E.A, E.B(3u8)]\nx\n','[E.A, E.B(3)]\n'),
 'generic2':('data B<T>(val x: T, val y: U8)\nenum O<T> { A(val v: T), N }\ndata Q(val b: B<U64>, val o: O<Bool>)\nQ(B(4u64, 1), O.A(true))\n','Q(B(4, 1), O.A(true))\n'),
 'generic':('data B<T>(val x: T)\nB(4u64)\n','B(4)\n'),
 'option':('val x: U64? = 3\nx\n','Some(3)\n'),
 'none':('val x: U64? = null\nx\n','None\n'),
 'result':('val x: Result<U8, Bool> = Err(true)\nx\n','Err(true)\n'),
 'bytes':('b"hi\\n"\n','x"68690a"\n'),
 'string':('"hi"\n','x"6869"\n'),
 'buf':('var b = Buf<U64>()\nb.push(3)\nb.push(4)\nb\n','Buf[3, 4]\n'),
 'float':('0.0f64 / 0.0f64\n','f64:0x7ff8000000000000\n'),
 'iores':('io.out.println(b"a")\n(io.args.len(), 70000)\n','a\n(2, 70000)\n'),
}
E={
 'dup':('fun main(): U64 = 1\nval x = 2\n',1,'dup.clvs:1:1: a script with top-level statements has an implicit `main`; rename this declaration\n'),
 'nothing':('fun f(): U64 = 1\n',2,'nothing.clvs: nothing to run: no top-level statements and no `main`\n'),
 'name':('val x = 1\ny\n',1,'name.clvs:2:1: unknown name `y`\n'),
 'moreargs':('fun main(a: U64): U64 = a\n',1,'moreargs.clvs: `main` takes 1 arguments, got 0\n'),
}
ARGS=['a b','$c"']
def script(f,*o,at=None): return run(c,'script','--cache',at or CACHE,*o,f,'--',*ARGS,inp=b'hello')
def scripts():
    d=W/'s'; d.mkdir()
    for n,x in {**S,**R,**E}.items(): (d/f'{n}.clvs').write_text(x[0])
    def one(n):
        x=S[n]; f=d/f'{n}.clvs'; want=(x[1],x[2].encode(),x[3].encode()); nat=(x[1],(x[4] if len(x)>4 else x[2]).encode(),x[3].encode())
        got=script(f),script(f),script(f,'--native'); return got==(want,want,nat),(n,got)
    got=each(one,S); check(all(g for g,_ in got),f'script and --native: {len(S)} scripts',[x for g,x in got if not g])
    def res(n): f=d/f'{n}.clvs'; a,b=script(f),script(f,'--native'); return a==(0,R[n][1].encode(),b'') and b[0]==1 and (b'run it without --native' in b[2] or b'--exe: `main` returns Unit' in b[2]),(n,a,b)
    got=each(res,R); check(all(g for g,_ in got),f'script: {len(R)} other results, which --native refuses',[x for g,x in got if not g])
    def err(n): a=script(d/f'{n}.clvs'); return a==(E[n][1],b'',f'{d}/{E[n][2]}'.encode()),(n,a)
    got=each(err,E); check(all(g for g,_ in got),f'script: {len(E)} errors',[x for g,x in got if not g])
    for o in (['--interp=spec'],['--test'],['--root','.'],['--net','f']):
        r=run(c,'script',*o,d/'sum.clvs'); check(r[0]==125 and not r[1] and b'needs the Lean `clever`' in r[2],f'script {o[0]} is left to Lean',r)
    (d/'map.clvs').write_text('var m = Map<U64, U64>()\nm.set(1, 2)\nm\n'); r=script(d/'map.clvs'); check(r[0]==125 and not r[1],'a result it cannot print is left to Lean',r)
    (d/'s125.clvs').write_text('io.out.print(b"")\n125u8\n'); r=script(d/'s125.clvs'); check(r[0]==3,'125 is never the status of the script',r)
    for a in ([],['--nope','x'],['a','b']): check(run(c,'script',*a)[0]==2,f'script {a}: usage')
    r=script(d/'gone.clvs'); check(r[0]==2 and b'cannot read' in r[2],'script of a missing file',r)
def script_cache():
    d=W/'sc'; d.mkdir(); f=d/'x.clvs'; at=str(d/'c')
    def go(): r=script(f,'--time',at=at); return r[1],b'nat_build' in r[2]
    f.write_text('val a = 1\na\n'); time.sleep(.1); a=go(); time.sleep(.1); f.write_text('val a = 2\na\n'); time.sleep(.1); b=go(),go()
    check(a==(b'1\n',True) and b[0]==(b'2\n',True),'script: an edit is built',(a,b))
    check(b[1]==(b'2\n',False),'script: the second run uses the ticket',b)
    f.write_text('io.out.println(b"x")\n'); time.sleep(.1); r=go(),go(); check(r==((b'x\n',True),(b'x\n',False)),'script: a result becomes output',r)
def script_parity():
    d=W/'sp'; d.mkdir()
    for n,x in {**S,**R,**E}.items(): (d/f'{n}.clvs').write_text(x[0])
    env={**os.environ,'CLEVER_CACHE':str(W/'leancache')}
    todo=[(d/f'{n}.clvs',o) for n in {**S,**R,**E} for o in ([],['--native'])]
    todo+=[(f'tests/script/{n}.clvs',o) for n in ('basic','shares','import_std','laws','laws_fail') for o in ([],['--native'])]
    def one(x):
        f,o=x; e={**env,'CLEVER_CACHE':str(W/'leancache'/f'{pathlib.Path(f).stem}')}
        return run(L,'script',*o,f,'--',*ARGS,inp=b'hello',env=e),script(f,*o)
    got=each(one,todo); check(all(a==b for a,b in got),f'script: {len(todo)} runs as Lean',[(str(x[0]),x[1],a,b) for x,(a,b) in zip(todo,got) if a!=b])
    a=[run(x,'script',*o,'tools/torture/gen.clvs','--','5','--profile','heap') for x,o in ((L,[]),(c,['--cache',CACHE]))]
    auto={**os.environ,'CLEVER_ENGINE':'auto','CLEVER_LEAN_BIN':L}; o=['tests/script/io.clvs','--root','tests/script/root','--','three.txt','one.txt']
    r=run(c,'script',*o,env=auto); check(r==(0,b'three.txt: 3\none.txt: 1\ntotal: 4\n',b''),'script --root goes to Lean',r)
    check(a[0]==a[1] and a[0][0]==0 and len(a[0][1])>1000,'tools/torture/gen.clvs as Lean',[(x[0],len(x[1]),x[2]) for x in a])

def timings():
    d=W/'t'; d.mkdir(); (d/'caps.clvr').write_text(CAPS); (d/'s.clvs').write_text(S['sum'][0])
    big='lib/nat/src/opt_simplify.clvr'
    def ms(*a):
        ts=[]
        for _ in range(9): t=time.perf_counter(); run(*a); ts.append((time.perf_counter()-t)*1000)
        return f'{sorted(ts)[4]:.1f}'
    f=d/'s.clvs'; run(c,'script','--cache',CACHE,f)
    rows=[('fmt --check (small file)','fmt','--check',d/'s.clvs'),(f'fmt --check ({len(open(big).read().splitlines())} lines)','fmt','--check',big),('check --effects','check','--effects',d/'caps.clvr'),('hash','hash',d/'caps.clvr'),('script (ticket)','script',f)]
    for n,*a in rows: print(f'time {n}: cleverc {ms(c,*a,*([] if a[0]=="fmt" else ["--cache",CACHE]))} ms'+(f', Lean {ms(L,*a)} ms' if L else ''))
    ts=[]
    for k in range(5): f.write_text(f'val a = {k+100}\na\n'); t=time.perf_counter(); run(c,'script','--cache',CACHE,f); ts.append((time.perf_counter()-t)*1000)
    print(f'time script (built): cleverc {sorted(ts)[2]:.1f} ms')
try:
    # a ticket test looks at times, so it is alone
    script_cache()
    parts=[fmt,fmt_cases,fmt_again,effects,hashes,scripts]
    if L:
        print('Lean:',L)
        parts+=[fmt_parity,lambda: core_parity(['check','--effects']),lambda: core_parity(['hash']),script_parity]
    elif '--lean' in sys.argv: check(False,'no Lean `clever` with the sources of this tree')
    with cf.ThreadPoolExecutor(3) as ex:
        for f in [ex.submit(p) for p in parts]: f.result()
    timings()
finally:
    if '--keep' not in sys.argv: shutil.rmtree(W,ignore_errors=True)
print(f'{len(bad)} BAD: {bad}' if bad else 'all pass'+('' if L else ' (not compared: no Lean `clever` with the sources of this tree)'))
sys.exit(bool(bad))
