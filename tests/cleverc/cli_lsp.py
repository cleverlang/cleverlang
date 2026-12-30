#!/usr/bin/env python3
"""`cleverc lsp`: cli_lsp.py COMPILER [SECTION..], from the repository root. A session from initialize to exit over
pipes, the transcripts of the Lean server (tests/lsp), packages with unsaved files, URIs, framing, exit
statuses, and the time from didChange to publishDiagnostics."""
import json, os, pathlib, re, shutil, statistics, subprocess, sys, tempfile, threading, time
c=os.path.abspath(sys.argv[1]); root=os.getcwd(); W=pathlib.Path('lib/cleverc/out')/f'lsp-{os.getpid()}'; W.mkdir(parents=True)
bad=[]
def check(ok,why,more=''):
    print('ok ' if ok else 'BAD',why,'' if ok else str(more)[:900],flush=True)
    if not ok: bad.append(why)
def uri(p): return 'file://'+os.path.join(root,str(p))
def frame(m):
    b=m if isinstance(m,bytes) else json.dumps(m).encode()
    return b'Content-Length: %d\r\n\r\n'%len(b)+b
class Server:
    def __init__(s,*flags,env=None,cwd=None):
        s.p=subprocess.Popen([c,'lsp',*flags],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,cwd=cwd)
        s.id=0; s.dog=threading.Timer(120,s.p.kill); s.dog.daemon=True; s.dog.start()
    def raw(s,b): s.p.stdin.write(b); s.p.stdin.flush()
    def send(s,m): s.raw(frame(m))
    def recv(s):
        n=None
        while (l:=s.p.stdout.readline().strip()):
            k,v=l.split(b':',1)
            if k.lower()==b'content-length': n=int(v)
        if n is None: raise SystemExit(f'BAD the server ended: {s.p.stderr.read().decode()}')
        return json.loads(s.p.stdout.read(n))
    def note(s,method,**params): s.send({'jsonrpc':'2.0','method':method,'params':params})
    def ask(s,method,**params):
        s.id+=1; s.send({'jsonrpc':'2.0','id':s.id,'method':method,'params':params}); r=s.recv()
        assert r.get('id')==s.id,r
        return r
    def get(s,method,u,line=None,ch=None,**more):
        if line is not None: more['position']={'line':line,'character':ch}
        r=s.ask('textDocument/'+method,textDocument={'uri':u},**more); return r.get('result',r.get('error'))
    def diags(s,u):
        r=s.recv(); assert r['method']=='textDocument/publishDiagnostics' and r['params']['uri']==u,r
        return r['params']['diagnostics']
    def open(s,u,text): s.note('textDocument/didOpen',textDocument={'uri':u,'languageId':'clever','version':1,'text':text}); return s.diags(u)
    def edit(s,u,text): s.note('textDocument/didChange',textDocument={'uri':u,'version':2},contentChanges=[{'text':text}]); return s.diags(u)
    def end(s,shutdown=True):
        if shutdown: assert s.ask('shutdown')['result'] is None
        s.note('exit'); out=s.p.stdout.read(); s.p.stdin.close(); r=s.p.wait(20); s.dog.cancel()
        return r if out==b'' else out
def span(d): r=d['range']; return (r['start']['line'],r['start']['character'],r['end']['line'],r['end']['character'])
def at(text,what,nth=0,by=0):
    i=-1
    for _ in range(nth+1): i=text.index(what,i+1)
    before=text[:i+by]; line=before.count('\n'); return line,len(before[before.rfind('\n')+1:].encode('utf-16-le'))//2

OK='''// é𝕊 a session
data Point(val x: U64, val y: U64)
enum Shape { Dot, Circle(val r: U64) }
trait Area { fun area(&this): U64 }
impl Area for Point { fun area(&this): U64 = this.x *% this.y }
const LIMIT: U64 = 10

fun add(a: U64, b: U64): U64
  requires a < LIMIT
  = a +% b

fun Point.sum(this): U64 = add(this.x % LIMIT, this.y)

export fun twice(x: U64): U64 {
  val y = x % LIMIT
  add(y, y)
}
'''
def session():
    u=uri(W/'a.clvr'); s=Server('--stdio')   # the file is never on disk
    caps=s.ask('initialize',processId=None,rootUri=uri(''),capabilities={})['result']['capabilities']
    check(caps['textDocumentSync']==1 and all(caps.get(k) for k in ['hoverProvider','definitionProvider','documentSymbolProvider']),'initialize',caps)
    s.note('initialized')
    check(s.open(u,OK)==[],'didOpen: no diagnostics')
    wrong=OK.replace('add(y, y)','add(y, true)'); d=s.edit(u,wrong); l,ch=at(wrong,'true')
    check(len(d)==1 and span(d[0])==(l,ch,l,ch+4) and d[0]['severity']==1 and 'expected U64, found Bool' in d[0]['message'],'didChange: a type error at its token',d)
    # columns are UTF-16 units: the first letter takes one, the second two
    wide=OK.replace('  add(y, y)','  /* é𝕊 */ add(y, nope)'); d=s.edit(u,wide); l,ch=at(wide,'nope')
    check(len(d)==1 and span(d[0])==(l,ch,l,ch+4),'UTF-16 columns',(d,l,ch))
    broken=OK.replace('val y = x % LIMIT','val = x % LIMIT'); d=s.edit(u,broken); l,ch=at(broken,'val =',by=4)
    check(len(d)==1 and span(d[0])[:2]==(l,ch) and 'expected' in d[0]['message'],'didChange: a syntax error',d)
    check(s.get('hover',u,l,ch) is None and s.get('documentSymbol',u)==[],'requests while the text does not parse')
    two=OK.replace('this.y)','no1)').replace('add(y, y)','no2'); d=s.edit(u,two)
    check([span(x)[0] for x in d]==[at(two,'no1')[0],at(two,'no2')[0]],'every error is published',d)
    d=s.edit(u,OK.replace('= add(this.x','= "x').replace('LIMIT, this.y','')); check(len(d)>=1,'a lexical error',d)
    check(s.edit(u,OK)==[],'didChange: the fix clears them')
    h=s.get('hover',u,*at(OK,'add(y')); v=h and h['contents']['value']
    check(h and h['contents']['kind']=='markdown' and v=='```clever\nfun add(a: U64, b: U64): U64\nrequires a < LIMIT\n```\neffects: `{abort}`' or v and v.endswith('effects: `{}`') and 'fun add(a: U64, b: U64): U64\nrequires' in v,'hover: a call has the signature',h)
    check(s.get('hover',u,*at(OK,'add(a'))['contents']['value']==v,'hover: so has the declaration')
    check('fun Point$sum(this: Point): U64' in s.get('hover',u,*at(OK,'sum('))['contents']['value'],'hover: a method')
    check(s.get('hover',u,*at(OK,'y, y'))['contents']['value']=='```clever\nval y: U64\n```','hover: a value')
    check(s.get('hover',u,*at(OK,'LIMIT',2))['contents']['value']=='```clever\nconst LIMIT: U64\n```','hover: a constant')
    check('data Point(x: U64, y: U64)' in s.get('hover',u,*at(OK,'Point',1))['contents']['value'],'hover: a type')
    check(s.get('hover',u,0,3) is None,'hover: a comment')
    g=s.get('definition',u,*at(OK,'add(y')); check(g['uri']==u and span(g)[:2]==at(OK,'fun add'),'definition: a function',g)
    g=s.get('definition',u,*at(OK,'y, y')); check(span(g)[:2]==at(OK,'val y = '),'definition: a local',g)
    g=s.get('definition',u,*at(OK,'Point',1)); check(g and span(g)[:2]==at(OK,'data Point'),'definition: a type',g)
    y=s.get('documentSymbol',u); got=[(x['name'],x['kind']) for x in y]
    check(got==[('Point',23),('Shape',10),('Area',11),('impl Area',5),('LIMIT',14),('add',12),('Point.sum',12),('twice',12)],'documentSymbol',got)
    x=y[6]; check(span({'range':x['selectionRange']})[:2]==at(OK,'sum(') and x['range']['start']['line']==at(OK,'fun Point.sum')[0],'its ranges',x)
    s.note('textDocument/didSave',textDocument={'uri':u}); check(s.diags(u)==[],'didSave')
    s.note('textDocument/didClose',textDocument={'uri':u}); check(s.diags(u)==[] and s.get('hover',u,1,1) is None,'didClose')
    check(s.ask('workspace/symbol',query='')['error']['code']==-32601,'an unknown request')
    s.note('$/cancelRequest',id=1)
    r=s.end(); check(r==0,'shutdown and exit: 0',r)
    s=Server(); s.ask('initialize'); r=s.end(False); check(r==1,'exit alone: 1',r)
    s=Server(); s.p.stdin.close(); check(s.p.wait(20)==1,'end of input alone: 1'); s.dog.cancel()

# The Lean server's own transcripts; cleverc has no formatter, and says so.
def transcripts():
    for n in ['session','features']:
        r=subprocess.run([sys.executable,'tests/lsp/client.py',c,f'tests/lsp/{n}.json'],capture_output=True,text=True,timeout=120)
        want=[json.loads(l) for l in open(f'tests/lsp/{n}.out.jsonl',encoding='utf-8')]; got=[json.loads(l) for l in r.stdout.splitlines()]
        steps=[x for x in json.load(open(f'tests/lsp/{n}.json',encoding='utf-8')) if x['method'] not in ('initialized','exit')]
        diff=[]
        for k,(a,b) in enumerate(zip(want,got)):
            m=steps[k]['method'] if k<len(steps) else 'exit'
            if m=='initialize':
                for x in (a,b): x['result'].pop('serverInfo'); x['result']['capabilities'].pop('documentFormattingProvider',None)
            if m=='textDocument/formatting':
                if b.get('error',{}).get('code')!=-32601: diff.append((m,b))
            elif a!=b: diff.append((m,a,b))
        check(len(want)==len(got) and not diff,f'the messages of clever lsp: {n}, {len(want)}',diff[:2] or r.stderr)

def packages():
    d=W/'a+b %#'; (d/'src').mkdir(parents=True); (d/'clever.toml').write_text('[package]\nname = "demo"\n')
    a=d/'src'/'a.clvr'; b=d/'src'/'b.clvr'
    A='package demo\n\nimport std.strings.*\n\nfun f(s: &String): U64 = if (s.contains("x")) g(1) else 0\n'; B='package demo\n\n// one more\nfun g(x: U64): U64 = x +% 1\ndata Pair(val a: U64)\n'
    a.write_text(A); b.write_text(B)
    enc=lambda p: uri(p).replace('%','%25').replace('+','%2B').replace('#','%23').replace(' ','%20'); ua,ub=enc(a),enc(b)
    s=Server(); s.ask('initialize')
    check(s.open(ua,A)==[],'a file of a package, percent-encoded')
    g=s.get('definition',ua,*at(A,'g(1')); check(g and g['uri']==ub and span(g)[:2]==(3,0),'definition: another file',(g,ub))
    g=s.get('definition',ua,*at(A,'contains')); check(g and g['uri']==uri('lib/std/src/strings/strings.clvr') and 'fun String.contains' in open('lib/std/src/strings/strings.clvr').read().split('\n')[g['range']['start']['line']],'definition: the standard library',g)
    h=s.get('hover',ua,*at(A,'g(1')); check(h and 'fun g(x: U64): U64' in h['contents']['value'],'hover: an imported function',h)
    h=s.get('hover',ua,*at(A,'contains')); check(h and 'contains' in h['contents']['value'] and 'effects' in h['contents']['value'],'hover: a method after its dot',h)
    # an unsaved change of the other file counts, and closing it takes it back
    s.open(ub,B.replace('fun g(x: U64): U64 = x +% 1','fun g(x: Bool): U64 = 1')); d1=s.edit(ua,A)
    check(len(d1)==1 and span(d1[0])[:2]==at(A,'1)'),'an open file replaces the one on disk',d1)
    A2=A+'fun p(q: Pair): U64 = q.a\n'; s.note('textDocument/didClose',textDocument={'uri':ub}); s.diags(ub); check(s.edit(ua,A2)==[],'until it is closed')
    g=s.get('definition',ua,*at(A2,'Pair')); check(g and g['uri']==ub and span(g)[:2]==(4,0),'definition: an imported type',g)
    # errors of another file stand at the start and name it
    s.open(ub,B+'fun h(): U64 = "a\nfun i(): U64 = "b\n'); d1=s.edit(ua,A)
    check(len(d1)==2 and all(span(x)==(0,0,0,0) and re.search(r'b\.clvr:[67]:\d+: ',x['message']) for x in d1),'errors of another file',d1)
    n=d/'src'/'new.clvr'; check(s.open(enc(n),'package demo\n\nfun n(): U64 = g(2)\n')!=[],'(and in each file that needs it)')
    s.edit(ub,B); check(s.edit(enc(n),'package demo\n\nfun n(): U64 = g(2)\n')==[],'a file that is not on disk')
    d1=s.edit(ua,A.replace('std.strings.*','std.')); check(d1 and 'after `import`' in d1[0]['message'],'an incomplete import',d1)
    d1=s.edit(ua,A+'val s = "open\n'); check(d1 and not any('`package`' in x['message'] or '`import`' in x['message'] for x in d1),'a lexical error keeps the header',d1)
    check(s.end()==0,'exit')
    o='file:///elsewhere/x.clvr'; s=Server(); s.ask('initialize')
    check(s.open(o,OK)==[] and s.get('definition',o,*at(OK,'add(y'))['uri']==o,'a file outside the directory')
    d1=s.edit(o,A); check(len(d1)==1 and 'CLEVER_ROOT' in d1[0]['message'],'with imports it says what to do',d1); s.end()
    # the workspace of a user: another directory, where the toolchain is found by the compiler's own place
    with tempfile.TemporaryDirectory() as t:
        x='file://'+os.path.join(t,'x.clvr'); T='import std.strings.*\n\nfun f(s: &String): Bool = s.contains("x")\n'
        env={k:v for k,v in os.environ.items() if not k.startswith('CLEVER_')}
        s=Server(cwd=t,env=dict(env,PWD='/nowhere')); s.ask('initialize'); check(s.open(x,T)==[],'a workspace elsewhere')
        g=s.get('definition',x,*at(T,'contains')); check(g and os.path.realpath(g['uri'][7:])==os.path.realpath('lib/std/src/strings/strings.clvr'),'definition: std from there',g)
        check(s.end()==0 and os.listdir(t)==[],'and nothing is written there',os.listdir(t))
    # the whole disk, with an environment whose PWD is not it
    s=Server('--toolchain',root,env=dict(os.environ,CLEVER_ROOT='/',PWD='/')); s.ask('initialize')
    check(s.open(ua,A)==[],'CLEVER_ROOT=/ with an absolute --toolchain'); s.end()

def framing():
    u=uri(W/'f.clvr'); s=Server(); s.raw(b'Content-Length: x\r\n\r\n'); r=s.recv(); check(r['id'] is None and r['error']['code']==-32700,'a bad length',r)
    s.raw(frame(b'{"a":')); check(s.recv()['error']['code']==-32700,'a body that is not JSON')
    s.raw(frame(b'"\xff"')); check(s.recv()['error']['code']==-32700,'a body that is not UTF-8')
    m=json.dumps({'jsonrpc':'2.0','id':'α"1','method':'initialize','params':{}},ensure_ascii=False).encode()
    for x in b'\r\ncontent-length:%d\r\nContent-Type: x\r\n\r\n'%len(m)+m: s.raw(bytes([x]))
    r=s.recv(); check(r['id']=='α"1' and 'result' in r,'one byte at a time, a string id',r)
    big=OK+'// '+'é'*400000+'\n'; check(s.open(u,big)==[],'a document of 800 KB')
    # changes that arrive together: the last one is answered
    ch=lambda t: frame({'jsonrpc':'2.0','method':'textDocument/didChange','params':{'textDocument':{'uri':u},'contentChanges':[{'text':t}]}})
    s.raw(b''.join(ch(OK+f'fun z{k}(): U64 = no{k}\n') for k in range(6))); d=[]
    while not d or 'no5' not in d[-1][0]['message']: d.append(s.diags(u))
    check(len(d)<=6 and s.end()==0,f'6 changes at once, {len(d)} answers')

def latency():
    std='import std.strings.*\nimport std.json.*\n\nfun keys(s: &String): U64 { val j = parseJson(s); if (j is Err) { return 0 }; j!!.size() }\nfun has(s: &String): Bool = s.trim().contains("a")\n'
    big=open('lib/cleverc/src/main.clvr').read()
    env={k:v for k,v in os.environ.items() if not k.startswith('CLEVER_')}; away=tempfile.mkdtemp()
    for name,u,text,n in [('one file',uri(W/'l.clvr'),OK,60),('one file, in another directory',uri(os.path.join(away,'l.clvr')),OK,60),('std.strings and std.json',uri(W/'m.clvr'),std,16),('cleverc itself (main.clvr)',uri('lib/cleverc/src/main.clvr'),big,6)]:
        s=Server(cwd=away,env=env) if away in u else Server(); s.ask('initialize'); d=s.open(u,text); check(d==[],f'{name}: clean',d); ts=[]
        for k in range(n):
            t=text+(f'fun lat{k}(): U64 = {k}\n' if k%2 else f'fun lat{k}(): U64 = true\n'); a=time.perf_counter(); d=s.edit(u,t); ts.append((time.perf_counter()-a)*1e3)
            if len(d)!=1-k%2: check(False,f'{name}: edit {k}',d); break
        l,ch=at(text,re.search(r'\n(?:partial |suspend )*fun (\w+\()',text)[1]); s.edit(u,text); a=time.perf_counter(); h=s.get('hover',u,l,ch); h1=(time.perf_counter()-a)*1e3; a=time.perf_counter(); s.get('hover',u,l,ch); h2=(time.perf_counter()-a)*1e3
        check(h is not None,f'{name}: hover'); s.end(); ts.sort()
        print(f'   didChange -> publishDiagnostics, {name}: median {statistics.median(ts):.1f} ms, p95 {ts[int(len(ts)*.95)]:.1f} ms, min {ts[0]:.1f} ms; hover {h1:.1f} ms, again {h2:.1f} ms',flush=True)
    os.rmdir(away)
try:
    for t in [session,transcripts,packages,framing,latency]:
        if len(sys.argv)<3 or t.__name__ in sys.argv[2:]: t()
finally: shutil.rmtree(W,ignore_errors=True)
print('ALL PASS' if not bad else f'{len(bad)} FAILED: {bad}'); sys.exit(bool(bad))
