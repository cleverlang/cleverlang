#!/usr/bin/env python3
"""Whole-build tickets (`exe --cache DIR`), `cleverc run` and the Proc capability of programs
built by `cleverc exe`: exe_tickets.py COMPILER, from the repository root."""
import os, pathlib, shutil, subprocess, sys, time
c=os.path.abspath(sys.argv[1]); W=pathlib.Path('lib/cleverc/out/tickets-'+str(os.getpid())); shutil.rmtree(W,ignore_errors=True)
P=W/'p'; (P/'src/sub').mkdir(parents=True); (W/'dep').mkdir()
(P/'clever.toml').write_text('[package]\nname = "p"\n\n[deps]\ndep = { path = "../dep" }\n')
(W/'dep/clever.toml').write_text('[package]\nname = "dep"\n')
(W/'dep/a.clvr').write_text('package dep\nfun depth(): U64 = 1\n')
main='package p\nimport dep.depth\nimport self.sub.two\nfun main(io: Io) { io.out.println("v ${depth()} ${two()}".utf8) }\n'
(P/'src/main.clvr').write_text(main)
(P/'src/sub/s.clvr').write_text('package p\nfun two(): U64 = 2\n')
o=W/'out'; bad=0
def build(want,why,extra=(),out=None,sleep=.06):
    global bad
    time.sleep(sleep)
    r=subprocess.run([c,'exe',str(P/'src/main.clvr'),'-o',str(out or o),'--toolchain','.','--dev','--cache',str(W/'c'),'--time',*extra],capture_output=True,text=True)
    got='error' if r.returncode else 'hit' if 'unchanged' in r.stderr else 'build'
    ok=got==want; bad+=not ok
    print('ok ' if ok else 'BAD',why,got, '' if ok else r.stderr[:150])
    return r
def says(t):
    global bad
    g=subprocess.run([str(o)],capture_output=True,text=True).stdout.strip()
    if g!=t: bad+=1; print('BAD output',g,'expected',t)
build('build','first'); says('v 1 2'); build('hit','unchanged')
os.utime(P/'src/main.clvr'); build('hit','touched'); build('hit','after touched')
(W/'dep/a.clvr').write_text('package dep\nfun depth(): U64 = 5\n'); build('build','dependency edited'); says('v 5 2'); build('hit','again')
(P/'src/sub/t.clvr').write_text('package p\nfun three(): U64 = 3\n'); build('build','module file added'); build('hit','again')
(P/'src/new').mkdir(); build('hit','empty directory added'); build('hit','again')
(P/'src/new/n.clvr').write_text('package p\nfun broken(\n'); build('error','file in it, broken'); build('error','still')
os.unlink(P/'src/new/n.clvr'); build('hit','file removed')
os.unlink(o); build('build','output deleted'); o.write_bytes(b'x'); build('build','output replaced'); says('v 5 2'); os.chmod(o,0o644); build('build','mode changed'); says('v 5 2')
build('build','other level',['-O2']); build('build','other output',out=W/'out2'); build('build','back to --dev, output overwritten by -O2'); build('hit','again')
(W/'dep/clever.toml').write_text('[package]\nname = "depx"\n'); build('error','manifest renamed'); (W/'dep/clever.toml').write_text('[package]\nname = "dep"\n'); build('hit','manifest back')
for f in (W/'c').glob('ticket-*'): f.write_bytes(f.read_bytes()[:-9])
build('build','damaged tickets'); build('hit','again')
(P/'src/main.clvr').write_text(main+'// x\n'); build('build','fresh edit, no wait',sleep=0)
# the output beside the sources
Q=W/'q'; Q.mkdir(); (Q/'h.clvr').write_text('fun main(io: Io) { io.out.println(b"q") }\n'); time.sleep(.06)
for want in ('build','hit','hit'):
    r=subprocess.run([c,'exe',str(Q/'h.clvr'),'-o',str(Q/'h'),'--toolchain','.','--cache',str(W/'c'),'--time'],capture_output=True,text=True)
    g='hit' if 'unchanged' in r.stderr else 'build'; print('ok ' if g==want else 'BAD','beside',g); bad+=g!=want
# run
(Q/'r.clvr').write_text('''partial fun main(io: Io): U8 {
  val (out,err,inp,fs,clock,rng,net,args) = io
  for (j in 0u64 until args.len()) { out.write(args.bytes(j)); out.write(b"|") }
  err.println(b"to err")
  var b = Bytes.zeros(4)
  out.println("${inp.read(b)}".utf8)
  args.len().truncU8()
}
''')
def run(args,out,code,err='to err\n'):
    global bad
    r=subprocess.run([c,'run',str(Q/'r.clvr'),'--toolchain','.','--cache',str(W/'c'),*args],capture_output=True,text=True,input='abcd')
    ok=(r.stdout,r.returncode,r.stderr)==(out,code,err); bad+=not ok
    print('ok ' if ok else 'BAD','run',args,(r.stdout,r.returncode,r.stderr) if not ok else '')
run([],'0\n',0); run(['--','a','','-o','b c','--'],'a||-o|b c|--|0\n',5); run(['-O2','--','x'],'x|0\n',1); run(['--dev'],'0\n',0)
(Q/'r.clvr').write_text('fun main(io: Io) { io.out.println(b"new") }\n'); run([],'new\n',0,''); run([],'new\n',0,'')
r=subprocess.run([c,'run',str(Q/'r.clvr'),'-o','x','--toolchain','.'],capture_output=True,text=True); print('ok ' if r.returncode==1 else 'BAD','run refuses -o'); bad+=r.returncode!=1
# Proc: exit statuses, signals, time limits, missing programs and more output than a pipe holds
PROC=r'''partial fun show(io: &mut Out, r: ProcOutput?) {
  if (r == null) { io.println(b"null"); return }
  io.println("status=${r.status} timedOut=${r.timedOut} out=${r.out.len} err=${r.err.len}".utf8)
  if (r.out.len < 200) { io.write(r.out) }
  if (r.err.len < 200) { io.write(r.err) }
}
partial fun main(io: Io, proc: Proc) {
  val (out,err,inp,fs,clock,rng,net,args) = io
  var a = Buf<Bytes>()
  a.push(b"hello"); a.push(b"wide world"); a.push(b"")
  show(out,proc.run(b"/bin/echo",a))
  var c = Buf<Bytes>()
  c.push(b"-c"); c.push(b"echo out; echo err >&2; cat; pwd | grep -c tests; exit 7")
  show(out,proc.runIn(b"sh",c,b"tests",5000))
  var d = Buf<Bytes>()
  d.push(b"-c"); d.push(b"kill -9 $$")
  show(out,proc.run(b"sh",d))
  var e = Buf<Bytes>()
  e.push(b"5")
  show(out,proc.runIn(b"sleep",e,b"",50))
  show(out,proc.run(b"/no/such",e))
  show(out,proc.run(b"nosuchprogram",e))
  var f = Buf<Bytes>()
  f.push(b"-c"); f.push(b"head -c 3000000 /dev/zero; head -c 200001 /dev/zero >&2; exec >&- 2>&-; sleep 0.05; exit 3")
  show(out,proc.runIn(b"sh",f,b"",9000))
  for (i in 0u64 until 30u64) { val r = proc.run(b"/usr/bin/true",Buf<Bytes>()) ?: return; if (r.status != 0) { out.println(b"bad") } }
  out.println(b"done")
}
'''
WANT='''status=0 timedOut=false out=18 err=0
hello wide world 
status=7 timedOut=false out=6 err=4
out
1
err
status=137 timedOut=false out=0 err=0
status=137 timedOut=true out=0 err=0
null
null
status=3 timedOut=false out=3000000 err=200001
done
'''
(Q/'proc.clvr').write_text(PROC)
for level in ('-O0','--dev','-O2'):
    o3=Q/('proc'+level)
    r=subprocess.run([c,'exe',str(Q/'proc.clvr'),'-o',str(o3),'--toolchain','.',level],capture_output=True,text=True)
    g=subprocess.run([str(o3)],capture_output=True,text=True).stdout if r.returncode==0 else r.stderr
    print('ok ' if g==WANT else 'BAD','Proc',level); bad+=g!=WANT
# the optimizer removes a local of this program that a load bound still names
M=W/'m'; M.mkdir(); (M/'clever.toml').write_text('[package]\nname = "sm"\n')
(M/'m.clvr').write_text('package sm\nprivate suspend fun main(io: Io) { io.out.println(b"x") }\n')
for level in ('-O0','--dev','-O2','-O3'):
    r=subprocess.run([c,'exe',str(M/'m.clvr'),'-o',str(M/'m'),'--toolchain','.',level],capture_output=True,text=True)
    g=subprocess.run([str(M/'m')],capture_output=True,text=True).stdout if r.returncode==0 else f'exit {r.returncode}'
    print('ok ' if g=='x\n' else 'BAD','suspend main',level); bad+=g!='x\n'
print(f'{bad} checks fail' if bad else 'all checks pass')
if not bad: shutil.rmtree(W)
sys.exit(bad!=0)
