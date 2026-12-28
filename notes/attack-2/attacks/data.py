"""Numbers and texts in bulk, against Python."""
import random,subprocess,os,resource,math
from fractions import Fraction
os.chdir('/tmp/opencode/fresh1/a')
ENV=dict(os.environ,XDG_CACHE_HOME='/tmp/opencode/fresh1/cache',TMPDIR='/tmp/opencode/fresh1/tmp')
def lim(): resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30)); resource.setrlimit(resource.RLIMIT_CPU,(10,10))
def run(name,src,inp):
    open(f'f/{name}.tes','w').write(src)
    r=subprocess.run(['../copy/_build/default/bin/main.exe','build',f'f/{name}.tes','-o','b/'+name],capture_output=True,env=ENV,preexec_fn=lim); assert r.returncode==0,r.stderr.decode()
    r=subprocess.run(['b/'+name],input=inp.encode(),capture_output=True,preexec_fn=lim); assert r.returncode==0,(name,r.stderr)
    return r.stdout.decode()
R=random.Random(5); M=2**63
def i64():
    c=R.random()
    if c<.3: return R.randint(-20,20)
    if c<.5: return R.choice([M-1,-M,M-2,-M+1,2**62,-2**62,2**32,2**53,2**53+1,-2**53-1])
    if c<.8: return int(R.choice([1,-1])*2**R.uniform(0,62.99))
    return R.randint(-M,M-1)
ps=[(i64(),i64()) for _ in range(20000)]
ps=[(a,b) for a,b in ps if b!=0 and not(a==-M and b==-1)]
src='''one(t: String) → I64 ← getOr2(I64.parse(t))
getOr2(r: Result I64 NumberError) → I64 ← match r
  Ok(n) → n
  Err(_) → 1 // 0
main(input: String) → String ← join(map(lines(input), l ↦
  ws ← map(words(l), one)
  a ← ws[0]
  b ← ws[1]
  c ← remainder(b, 30)
  f"{quotient(a, b)} {remainder(a, b)} {a // b} {a < b} {a ≤ b} {a = b} {compare(a, b)} {a ÷ b} {F64.from(a)} {formatFixed(a ÷ b, if c < 0 then -c else c)} {sum([a, b, -quotient(a, 2), -quotient(b, 2), -quotient(a, 2), -quotient(b, 2)])}"), "\\n")
'''
def frepr(x):
    s=repr(x)
    if 'e' in s: m,e=s.split('e'); m=m.rstrip('0').rstrip('.') if '.' in m else m; s=m+'e'+str(int(e))
    return s
q=lambda a,b: (abs(a)//abs(b))*(1 if (a<0)==(b<0) else -1)
bad=0
for (a,b),got in zip(ps,run('nums',src,'\n'.join(f'{a} {b}' for a,b in ps)).split('\n')):
    B=lambda x:'true' if x else 'false'
    d=float(a)/float(b); c=abs(math.fmod(b,30)) if abs(b)<2**53 else abs(b)%30
    r=a-q(a,b)*b
    want=[q(a,b),r,a//b,B(a<b),B(a<=b),B(a==b),(a>b)-(a<b),None,None,'%.*f'%(int(abs(b)%30),d),a+b-2*q(a,2)-2*q(b,2)]
    g=got.split(' ')
    for k,(w,x) in enumerate(zip(want,g)):
        if w is not None and str(w)!=x: bad+=1; print('num',a,b,k,w,x) if bad<15 else 0
    if float(g[7])!=d or float(g[8])!=float(a): bad+=1; print('float',a,b,g[7],d)
    if len(g[7].lstrip('-').replace('.','').split('e')[0].strip('0'))>len(frepr(d).lstrip('-').replace('.','').split('e')[0].strip('0')): bad+=1; print('longer',g[7],d)
print(len(ps),'pairs',bad,'bad')
# White_Space
WS=[9,10,11,12,13,32,133,160,5760,*range(8192,8203),8232,8233,8239,8287,12288]
AL=[chr(c) for c in WS]*2+list('abzé日🙂"\\\u200b\ufeff\u180e\x1c\x1f\u0301\u00c2\u2000')+[chr(x) for x in(0x7f,0x80,0x7ff,0x800,0xffff,0x10000,0x10ffff,0xd7ff,0xe000,0x84,0x86,0xa1,0x2029,0x202a,0x2027,0x3001,0x1681)]
def words(t):
    o=[];c=''
    for ch in t:
        if ord(ch) in WS:
            if c:o.append(c)
            c=''
        else: c+=ch
    return o+([c] if c else [])
src2='''main(input: String) → String ←
  ws ← words(input)
  ls ← lines(input)
  join([f"{length(input)} {length(ws)} {length(ls)} {isBlank(input)}", ..map(ws, w ↦ f"{length(w)}:{w}"), ..map(ls, l ↦ f"{length(l)}:{length(words(l))}:{isBlank(l)}:{padStart(l, 5, '\U0001f642')}:{padEnd(l, 4, 'é')}|"), f"{sort(ws) = sort(sort(ws))}", ..sort(ws)], "\\n")
'''
bad=0
for i in range(400):
    t=''.join(R.choice(AL) for _ in range(R.randint(0,60)))
    w=words(t); l=t.split('\n'); l=l[:-1] if l[-1]=='' else l
    B=lambda x:'true' if x else 'false'
    blank=lambda x:B(all(ord(c) in WS for c in x))
    want='\n'.join([f'{len(t)} {len(w)} {len(l)} {blank(t)}']+[f'{len(x)}:{x}' for x in w]+[f'{len(x)}:{len(words(x))}:{blank(x)}:{x.rjust(5,chr(0x1f642))}:{x.ljust(4,"é")}|' for x in l]+['true']+sorted(w))
    if i==0: got=run('texts',src2,t)
    else:
        r=subprocess.run(['b/texts'],input=t.encode(),capture_output=True,preexec_fn=lim); got=r.stdout.decode()
    if got!=want: bad+=1; print('text',repr(t),repr(got),repr(want)) if bad<4 else 0
print('400 texts',bad,'bad')
