"""mutate.py SEED COUNT : damages good programs token by token. The compiler has to answer with a message (exit 1) or accept;
what it accepts has to build. Prints crashes, time-outs, and what check accepts and build refuses."""
import random,re,sys,os,subprocess,resource,glob
from concurrent.futures import ThreadPoolExecutor
ROOT='/tmp/opencode/fresh1'; T=ROOT+'/copy/_build/default/bin/main.exe'
ENV=dict(os.environ,XDG_CACHE_HOME=ROOT+'/cache',TMPDIR=ROOT+'/tmp'); D=ROOT+'/mu'; os.makedirs(D,exist_ok=True)
files=sorted(glob.glob(ROOT+'/p/[0-9]*.tes')+glob.glob(ROOT+'/a/f/*.tes')+glob.glob(ROOT+'/copy/test/*.tes')+glob.glob(ROOT+'/copy/programs/*/program.tes'))
files=[f for f in files if os.path.getsize(f)<9000 and os.path.getsize(f)>60 and 'bad8' not in f]
TOK=re.compile(r'"(?:\\.|[^"\\])*"|\w+|\s+|\.\.[=<]?|[^\w\s]',re.S)
def lim():
    resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30)); resource.setrlimit(resource.RLIMIT_CPU,(5,5)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def sh(c):
    try: r=subprocess.run(c,stdin=subprocess.DEVNULL,capture_output=True,env=ENV,preexec_fn=lim,timeout=30)
    except subprocess.TimeoutExpired: return ('TIMEOUT','','')
    return r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')
def mk(seed):
    r=random.Random(seed); src=open(r.choice(files),errors='replace').read(); t=TOK.findall(src)
    for _ in range(r.choice([1,1,1,2,3])):
        i=r.randrange(len(t)); k=r.randrange(7)
        if k==0: del t[i]
        elif k==1: t.insert(i,t[i])
        elif k==2: j=r.randrange(len(t)); t[i],t[j]=t[j],t[i]
        elif k==3: t[i]=r.choice(t)
        elif k==4:
            same=[x for x in t if x[:1].isalpha()==t[i][:1].isalpha() and x.strip() and x[:1].isupper()==t[i][:1].isupper()]
            if same: t[i]=r.choice(same)
        elif k==5: t.insert(i,r.choice(['(',')','[',']','⟨','⟩','→','←','↦',',','|','?','..','if ','match ','0','"x"','_','-','\n','\n  ','uses stdout\n','{','}','f"','None','Dict.from([])','[]']))
        elif k==6: j=min(len(t),i+r.randint(1,8)); del t[i:j]
        if not t: t=['x']
    return ''.join(t)
def one(seed):
    f=f'{D}/m{seed}.tes'; open(f,'w').write(mk(seed)); keep=False
    r=sh([T,'check',f]); out=None
    if r[0] not in(0,1) or 'atal' in r[2] or 'xception' in r[2] or 'ailure' in r[2]: out=('CRASH' if r[0]!='TIMEOUT' and r[0]>=0 else 'KILLED')+f' {r[0]} '+r[2][-300:]
    elif r[0]==1 and not re.search(r':\d+:\d+: .',r[2]): out='NOPLACE '+r[2][:200]
    elif r[0]==0:
        s=open(f).read()
        cmds=[]
        if re.search(r'^main\(',s,re.M): cmds.append(['build',f,'-o',f'{D}/m{seed}'])
        cmds.append(['core',f]) if False else None
        for c in cmds:
            q=sh([T]+c)
            if q[0] and 'so far main' not in q[2]: out=f'{c[0]} {q[0]} '+q[2][-300:]
        if re.search(r'^(test|property) ',s,re.M) and not out:
            q=sh([T,'test',f])
            if q[0] not in(0,1,101,-9,-24,134,137,152) : out=f'test {q[0]} '+q[2][-300:]
            if 'mistake of the compiler' in q[2] or 'leak' in q[2]: out='test '+q[2][-300:]
        if os.path.exists(f'{D}/m{seed}'): os.remove(f'{D}/m{seed}')
    if not out: os.remove(f)
    return seed,out,r[0]
a,n=int(sys.argv[1]),int(sys.argv[2]); acc=0; seen={}
with ThreadPoolExecutor(6) as ex:
    for sd,o,c in ex.map(one,range(a,a+n)):
        acc+=c==0
        if o:
            k=re.sub(r'm\d+|\d+','N',o)[:90]; seen[k]=seen.get(k,0)+1
            if seen[k]<=2: print('--',sd,o.strip()[:500])
print(n,'mutants,',acc,'accepted,',sum(seen.values()),'odd'); 
for k,v in seen.items(): print(v,k)
