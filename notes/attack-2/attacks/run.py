"""run.py FILE.txt... : programs behind '@@@ name [args]' lines. Checks, tests, builds, runs plain and with TESSERA_CHECK=1; shows all."""
import subprocess, os, sys, resource, time
os.chdir('/tmp/opencode/fresh1/a')
env=dict(os.environ,XDG_CACHE_HOME='/tmp/opencode/fresh1/cache',TMPDIR='/tmp/opencode/fresh1/tmp')
T='/tmp/opencode/fresh1/copy/_build/default/bin/main.exe'
def lim():
    resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30)); resource.setrlimit(resource.RLIMIT_CPU,(10,10)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def sh(cmd,inp=b'',**e):
    t=time.time()
    try: r=subprocess.run(cmd,input=inp,capture_output=True,env=dict(env,**e),preexec_fn=lim,timeout=40)
    except subprocess.TimeoutExpired: return ('TIMEOUT','','')
    d=time.time()-t
    s=lambda b:(b.decode(errors='backslashreplace') if len(b)<900 else b[:450].decode(errors='backslashreplace')+f' ...{len(b)}... '+b[-150:].decode(errors='backslashreplace'))
    return (r.returncode,s(r.stdout),s(r.stderr)+(f'  [{d:.1f}s]' if d>1.5 else ''))
os.makedirs('f',exist_ok=True); os.makedirs('b',exist_ok=True)
def fmt(r): return f"{r[0]} | {r[1].rstrip()}" + (f" || {r[2].rstrip()}" if r[2] else '')
def go(name,src,args,inp):
    f=f'f/{name}.tes'; open(f,'w').write(src)
    print('==',name)
    r=sh([T,'check',f])
    if r[0]!=0 or r[1] or r[2]:
        print('  check',fmt(r)); 
        if r[0]: return
    if '\ntest ' in '\n'+src or '\nproperty ' in '\n'+src:
        r=sh([T,'test',f]); print('  test',fmt(r))
        q=sh([T,'test',f],TESSERA_CHECK='1')
        if q!=r: print('  testC',fmt(q))
    if '\nmain(' in '\n'+src:
        r=sh([T,'build',f,'-o','b/'+name])
        if r[0]: print('  build',fmt(r)); return
        r=sh(['b/'+name,*args],inp); print('  run',fmt(r))
        q=sh(['b/'+name,*args],inp,TESSERA_CHECK='1')
        if q!=r: print('  runC',fmt(q))
for a in sys.argv[1:]:
    cur=None
    items=[]
    for l in open(a):
        if l.startswith('@@@ '):
            p=l[4:].split(); cur=[p[0],'',p[1:],b'']; items.append(cur)
        elif l.startswith('<<< '): cur[3]=eval(l[4:]); cur[3]=cur[3] if isinstance(cur[3],bytes) else cur[3].encode()
        else: cur[1]+=l
    for i in items: go(*i)
