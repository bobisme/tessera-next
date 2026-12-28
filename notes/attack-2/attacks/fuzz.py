"""fuzz.py SEED COUNT [JOBS] : random programs with a second answer from Python.
Each generated piece is (text, precedence, function of the environment). Brackets only where the table of the guide wants them."""
import random, sys, os, subprocess, resource, shutil
from concurrent.futures import ThreadPoolExecutor
ROOT='/tmp/opencode/fresh1'
T=ROOT+'/copy/_build/default/bin/main.exe'
ENV=dict(os.environ,XDG_CACHE_HOME=ROOT+'/cache',TMPDIR=ROOT+'/tmp')
D=ROOT+'/fz'; os.makedirs(D,exist_ok=True); os.makedirs(ENV['TMPDIR'],exist_ok=True)

class Ret(Exception): pass
class Big(Exception): pass
class Rec(dict):
    def __hash__(s): return hash(tuple(s.items()))
I,S,B='I','S','B'
def arr(t): return ('A',t)
def opt(t): return ('O',t)
def tup(*t): return ('T',)+t
def dic(t): return ('D',t)
def res(t,e): return ('R',t,e)       # e: tuple of error type names
RECS={}   # name -> [(field,type)]
CASES={}  # type -> [(case,[types])]
def tn(t,top=True):
    if t==I: return 'I64'
    if t==S: return 'String'
    if t==B: return 'Bool'
    k=t[0]
    if k in('rec','sum'): return t[1]
    if k=='A': s='Array '+tn(t[1],False)
    elif k=='O': s='Option '+tn(t[1],False)
    elif k=='D': s='Dict String '+tn(t[1],False)
    elif k=='T': return '('+', '.join(tn(x) for x in t[1:])+')'
    elif k=='R': s='Result '+tn(t[1],False)+' '+(t[2][0] if len(t[2])==1 else '('+' | '.join(t[2])+')')
    return s if top else '('+s+')'
def q(s): return '"'+s.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('\t','\\t')+'"'
def qf(s): return s.replace('\\','\\\\').replace('"','\\"').replace('\n','\\n').replace('{','{{').replace('}','}}')
def show(t,v,top=True):
    if t==I: return str(v)
    if t==S: return v if top else q(v)
    if t==B: return 'true' if v else 'false'
    k=t[0]
    if k=='A': return '['+', '.join(show(t[1],x,False) for x in v)+']'
    if k=='T': return '('+', '.join(show(a,x,False) for a,x in zip(t[1:],v))+')'
    if k=='O': return 'None' if v is None else 'Some('+show(t[1],v[0],False)+')'
    if k=='D': return 'Dict.from(['+', '.join('('+q(a)+', '+show(t[1],b,False)+')' for a,b in v.items())+'])'
    if k=='rec': return '⟨'+', '.join(f+': '+show(ft,v[f],False) for f,ft in RECS[t[1]])+'⟩'
    if k=='sum':
        ts=dict(CASES[t[1]])[v[0]]
        return v[0]+('('+', '.join(show(a,x,False) for a,x in zip(ts,v[1:]))+')' if ts else '')
    if k=='R': return 'Ok('+show(t[1],v[1],False)+')' if v[0]=='Ok' else 'Err('+show(('sum',v[2]),v[1],False)+')'
def ck(n):
    if not -2**63<=n<2**63: raise Big()
    return n
def fold(f,xs,a):
    for x in xs: a=f(a,x)
    return a

class G:
    def __init__(s,seed):
        s.r=random.Random(seed); s.n=0; s.funs=[]; s.size=0
        RECS.clear(); CASES.clear()
    def name(s,p='v'): s.n+=1; return f'{p}{s.n}'
    def ty(s,d=2,first=False):
        c=s.r.random()
        if d==0 or c<.45: return s.r.choice([I,I,S,S,B])
        k=s.r.choice(['A','A','A','O','T','D','rec','sum'])
        if k=='rec' and RECS: return ('rec',s.r.choice(list(RECS)))
        if k=='sum' and any(x[0]=='U' for x in CASES): return ('sum',s.r.choice([x for x in CASES if x[0]=='U']))
        if k=='T': return tup(*[s.ty(d-1) for _ in range(s.r.choice([2,2,3]))])
        if k=='D': return dic(s.ty(d-1))
        if k=='O': return opt(s.ty(d-1))
        return arr(s.ty(d-1))
    def types(s):
        for i in range(2):
            RECS[f'R{i}']=[(f,s.ty(2)) for f in s.r.sample(['aa','bb','cc','dd','ee'],s.r.randint(2,4))]
            RECS[f'R{i}'].append((f'own{i}',s.r.choice([I,S,arr(I)])))
            CASES[f'U{i}']=[(f'U{i}{c}',[s.ty(1) for _ in range(s.r.choice([0,1,1,2]))]) for c in 'abcd'[:s.r.randint(2,4)]]
        for i in range(3):
            CASES[f'E{i}']=[(f'E{i}{c}',[s.ty(1) for _ in range(s.r.choice([0,1,2]))]) for c in 'ab']
    # ---- values
    def par(s,e,p): return e[0] if e[1]>=p else '('+e[0]+')'
    def lit(s,t,known=True):
        if t==I:
            v=s.r.choice([0,1,2,3,-1,7,10,-5,100,s.r.randint(-1000,1000)])
            return (str(v),10 if v>=0 else 9,lambda e:v)
        if t==S:
            v=s.r.choice(['','a','b','ab','é','x y','日本','"','\\','{z}','a\nb','🙂',' ']); return (q(v).replace('{','{').replace('}','}'),10,lambda e:v)
        if t==B:
            v=s.r.random()<.5; return ('true' if v else 'false',10,lambda e:v)
        return None
    def vars(s,t,env): return [n for n,x in env if x==t]
    def E(s,t,env,d,known=True,q_=None):
        """q_: the errors that ? may hand on here"""
        s.size+=1
        r=s.r
        vs=s.vars(t,env)
        if vs and r.random()<(.35 if d>0 else .8):
            n=r.choice(vs); return (n,10,lambda e:e[n])
        sub=lambda t2,k=False:s.E(t2,env,d-1,k,q_)
        if d>0:
            opts=[]
            fs=[f for f in s.funs if f[2]==t]
            if fs: opts+=['call']*3
            if q_:
                rf=[f for f in s.funs if f[2][0]=='R' and f[2][1]==t and set(f[2][2])<=set(q_)]
                if rf: opts+=['try']*6
            recs=[(n,x,f) for n,x in env if x[0]=='rec' for f,ft in RECS[x[1]] if ft==t]
            if recs: opts+=['field']*3
            tups=[(n,x,i) for n,x in env if x[0]=='T' for i,ft in enumerate(x[1:]) if ft==t]
            if tups: opts+=['tfield']*2
            opts+=['if','match','getor','fold'] if t[0]!='R' else (['if'] if known else ['match'])
            if t==I: opts+=['arith']*4+['len','sum','count','rem','indexlen']
            elif t==S: opts+=['fstr']*4+['join','pad']
            elif t==B: opts+=['cmp']*3+['logic']*3+['in','any']
            elif t[0]=='A': opts+=['map']*3+['spread']*3+['filter','sort','slice']+(['ents']*2 if t[1][0]=='T' and len(t[1])==3 and t[1][1]==S else [])+(['words','lines'] if t[1]==S else [])
            elif t[0]=='O': opts+=['get']*2+['dget']
            elif t[0]=='D': opts+=['insert']*3
            elif t[0]=='rec': opts+=['with']*3
            k=r.choice(opts)
            if k=='call':
                f=r.choice(fs); return s.call(f,env,d,q_)
            if k=='try':
                f=r.choice(rf); c=s.call(f,env,d,q_)
                es=f[2][2]
                def go(e,c=c):
                    v=c[2](e)
                    if v[0]=='Err': raise Ret(v)
                    return v[1]
                return (c[0]+'?',10,go)
            if k=='field': n,x,f=r.choice(recs); return (f'{n}.{f}',10,lambda e:e[n][f])
            if k=='tfield': n,x,i=r.choice(tups); return (f'{n}.{i}',10,lambda e:e[n][i])
            if k=='if':
                c=sub(B); a=sub(t,known); b=sub(t,known)
                return (f'if {c[0]} then {a[0]} else {b[0]}',0,lambda e:a[2](e) if c[2](e) else b[2](e))
            if k=='getor':
                o=s.E(opt(t),env,d-1,False,q_); a=sub(t,True)
                if r.random()<.4 : return (f'{s.par(o,2)} → getOr({a[0]})',2,lambda e:(lambda x,y:y if x is None else x[0])(o[2](e),a[2](e)))
                return (f'getOr({o[0]}, {a[0]})',10,lambda e:(lambda x,y:y if x is None else x[0])(o[2](e),a[2](e)))
            if k=='fold':
                t2=s.ty(1); xs=s.E(arr(t2),env,d-1,False,q_); a=sub(t,False)
                p,x=s.name('p'),s.name('x')
                b=s.E(t,env+[(p,t),(x,t2)],d-1,False,None)
                def go(e):
                    l=xs[2](e); st=a[2](e)
                    for y in l: st=b[2]({**e,p:st,x:y})
                    return st
                return (f'fold({xs[0]}, {a[0]}, ({p}: {tn(t)}, {x}) ↦ {b[0]})',10,go)
            if k=='match': pass
            if k=='arith':
                op=r.choice('+-×/'); 
                a=sub(I); b=sub(I)
                if op=='/':
                    v=r.choice([2,3,-2,7,-7]); return (f'{s.par(a,8)} // {v}',8,lambda e:ck(a[2](e)//v))
                if op=='×': 
                    v=r.choice([2,3,-1]); return (f'{s.par(a,8)} × {v}',8,lambda e:ck(a[2](e)*v))
                return (f'{s.par(a,7)} {op} {s.par(b,8)}',7,lambda e:ck(a[2](e)+b[2](e) if op=='+' else a[2](e)-b[2](e)))
            if k=='rem':
                a=sub(I); v=r.choice([2,3,10,-7]); return (f'remainder({a[0]}, {v})',10,lambda e:abs(a[2](e))%abs(v)*(1 if a[2](e)>=0 else -1))
            if k in('len','indexlen'):
                t2=r.choice([S,arr(s.ty(1)),dic(s.ty(1))]); a=s.E(t2,env,d-1,False,q_)
                if r.random()<.3: return (f'{s.par(a,2)} → length',2,lambda e:len(a[2](e)))
                return (f'length({a[0]})',10,lambda e:len(a[2](e)))
            if k=='sum': a=s.E(arr(I),env,d-1,False,q_); return (f'sum({a[0]})',10,lambda e:ck(sum(a[2](e))))
            if k in('count','any','filter'):
                t2=t[1] if k=='filter' else s.ty(1); xs=s.E(arr(t2),env,d-1,False,q_); x=s.name('x'); b=s.E(B,env+[(x,t2)],d-1,False,None)
                f=lambda e:[y for y in xs[2](e) if b[2]({**e,x:y})]
                g={'count':lambda e:len(f(e)),'any':lambda e:s.anyf(xs,b,x,e),'filter':f}[k]
                return (f'{k}({xs[0]}, {x} ↦ {b[0]})',10,g)
            if k=='fstr':
                parts=[]
                for _ in range(r.randint(1,3)):
                    if r.random()<.4: v=r.choice(['a ','{','é','"','\\n'.replace('\\n','\n'),'}',': ']); parts.append((qf(v),lambda e,v=v:v))
                    else:
                        t2=s.ty(1); a=s.E(t2,env,d-1,False,q_); parts.append(('{'+a[0]+'}',lambda e,a=a,t2=t2:show(t2,a[2](e))))
                return ('f"'+''.join(p[0] for p in parts)+'"',10,lambda e:''.join([p[1](e) for p in parts]))
            if k=='join':
                a=s.E(arr(S),env,d-1,True,q_); b=sub(S); return (f'join({a[0]}, {b[0]})',10,lambda e:(lambda x,y:y.join(x))(a[2](e),b[2](e)))
            if k=='pad':
                a=sub(S); w=r.randint(-1,6); f=r.choice('é0 ')
                if r.random()<.5: return (f"padStart({a[0]}, {w}, '{f}')",10,lambda e:a[2](e).rjust(w,f) if w>0 else a[2](e))
                return (f"padEnd({a[0]}, {w}, '{f}')",10,lambda e:a[2](e).ljust(w,f) if w>0 else a[2](e))
            if k=='cmp':
                if r.random()<.25:
                    a,b,c=sub(I),sub(I),sub(I); 
                    return (f'{s.par(a,6)} ≤ {s.par(b,6)} < {s.par(c,6)}',5,lambda e:(lambda x,y,z:x<=y<z)(a[2](e),b[2](e),c[2](e)) )
                if r.random()<.5:
                    t2=s.ty(2); a=s.E(t2,env,d-1,False,q_); b=s.E(t2,env,d-1,True,q_); n=r.random()<.3
                    return (f'{s.par(a,6)} {"≠" if n else "="} {s.par(b,6)}',5,lambda e:(a[2](e)==b[2](e))!=n)
                t2=r.choice([I,S,tup(I,S)]); a=s.E(t2,env,d-1,False,q_); b=s.E(t2,env,d-1,False,q_); op=r.choice('<≤>≥')
                key=lambda v:v
                return (f'{s.par(a,6)} {op} {s.par(b,6)}',5,lambda e:(lambda x,y:{'<':x<y,'≤':x<=y,'>':x>y,'≥':x>=y}[op])(a[2](e),b[2](e)))
            if k=='logic':
                op=r.choice('∧∨¬'); a=sub(B); b=sub(B)
                if op=='¬': return (f'¬{s.par(a,9)}',9,lambda e:not a[2](e))
                if op=='∧': return (f'{s.par(a,4)} ∧ {s.par(b,5)}',4,lambda e:a[2](e) and b[2](e))
                return (f'{s.par(a,3)} ∨ {s.par(b,4)}',3,lambda e:a[2](e) or b[2](e))
            if k=='in':
                t2=s.ty(1); a=s.E(t2,env,d-1,False,q_); b=s.E(arr(t2),env,d-1,False,q_)
                return (f'{s.par(a,6)} ∈ {s.par(b,6)}',5,lambda e:(lambda x,y:any(x==z for z in y))(a[2](e),b[2](e)))
            if k=='map':
                t2=s.ty(1); xs=s.E(arr(t2),env,d-1,False,q_); x=s.name('x')
                b=s.E(t[1],env+[(x,t2)],d-1,known and False,None)
                f=lambda e:[b[2]({**e,x:y}) for y in xs[2](e)]
                if r.random()<.35: return (f'{s.par(xs,2)} → map({x} ↦ {b[0]})',2,f)
                return (f'map({xs[0]}, {x} ↦ {b[0]})',10,f)
            if k=='spread':
                parts=[]
                for i in range(r.randint(1,3)):
                    if r.random()<.5: a=s.E(t[1],env,d-1,False,q_); parts.append((a[0],lambda e,a=a:[a[2](e)]))
                    else: a=s.E(t,env,d-1,False,q_); parts.append(('..'+s.par(a,10),a[2]))
                return ('['+', '.join(p[0] for p in parts)+']',10,lambda e:sum([list(p[1](e)) for p in parts],[]))
            if k=='sort':
                if t[1] in(I,S): a=sub(t); return (f'sort({a[0]})',10,lambda e:sorted(a[2](e)))
                a=sub(t); x=s.name('x'); b=s.E(r.choice([I,S]),env+[(x,t[1])],d-1,False,None)
                if r.random()<.5: return (f'sortBy({a[0]}, {x} ↦ {b[0]})',10,lambda e:sorted(a[2](e),key=lambda y:b[2]({**e,x:y})))
                return (f'sortBy({a[0]}, {x} ↦ descending({b[0]}))',10,lambda e:sorted(a[2](e),key=lambda y:b[2]({**e,x:y}),reverse=True) )
            if k=='slice':
                # filled up with one item, so that it never stops
                a=sub(t); b=s.E(t[1],env,d-1,False,q_); return (f'slice([{b[0]}, ..{s.par(a,10)}], 0, 1)',10,lambda e:(lambda y,z:[y])(b[2](e),a[2](e)))
            if k=='ents': a=s.E(dic(t[1][2]),env,d-1,False,q_); return (f'entries({a[0]})',10,lambda e:list(a[2](e).items()))
            if k=='words': a=sub(S); return (f'words({a[0]})',10,lambda e:a[2](e).split())
            if k=='lines': a=sub(S); return (f'lines({a[0]})',10,lambda e:(lambda x:(x[:-1] if x[-1]=='' else x))(a[2](e).split('\n')))
            if k=='get':
                a=s.E(arr(t[1]),env,d-1,False,q_); b=sub(I); return (f'get({a[0]}, {b[0]})',10,lambda e:(lambda x,i:(x[i],) if 0<=i<len(x) else None)(a[2](e),b[2](e)))
            if k=='dget':
                a=s.E(dic(t[1]),env,d-1,False,q_); b=sub(S)
                f=lambda e:(lambda x,i:(x[i],) if i in x else None)(a[2](e),b[2](e))
                if a[1]==10 and r.random()<.6: return (f'{a[0]}[{b[0]}]',10,f)
                return (f'get({a[0]}, {b[0]})',10,f)
            if k=='insert':
                a=sub(t); b=sub(S); c=s.E(t[1],env,d-1,True,q_); return (f'insert({a[0]}, {b[0]}, {c[0]})',10,lambda e:(lambda x,y,z:{**x,y:z})(a[2](e),b[2](e),c[2](e)))
            if k=='with':
                a=sub(t,True); fs=r.sample(RECS[t[1]],r.choice([1,1,2])); ps=[(f,s.E(ft,env,d-1,True,q_)) for f,ft in fs]
                def go(e):
                    v=Rec(a[2](e)); u=[(f,p[2](e)) for f,p in ps]
                    for f,x in u: v[f]=x
                    return v
                if a[0][0]=='⟨' or a[1]<10: 
                    return a
                return ('⟨..'+a[0]+', '+', '.join(f'{f}: {p[0]}' for f,p in ps)+'⟩',10,go)
        # constructors
        l=s.lit(t)
        if l: return l
        d2=max(d-1,0)
        k=t[0]
        if k=='A':
            n=r.choice([0,1,2,3]) if known else r.choice([1,2,3])
            xs=[s.E(t[1],env,min(d2,1),False,q_) for _ in range(n)]
            return ('['+', '.join(x[0] for x in xs)+']',10,lambda e:[x[2](e) for x in xs])
        if k=='O':
            if known and r.random()<.3: return ('None',10,lambda e:None)
            a=s.E(t[1],env,d2,known,q_); return (f'Some({a[0]})',10,lambda e:(a[2](e),))
        if k=='T':
            xs=[s.E(x,env,min(d2,1),known,q_) for x in t[1:]]; return ('('+', '.join(x[0] for x in xs)+')',10,lambda e:tuple([x[2](e) for x in xs]))
        if k=='D':
            n=r.choice([1,2,3]) if not known else r.choice([0,1,2]); xs=[(s.E(S,env,0,False,q_),s.E(t[1],env,min(d2,1),False,q_)) for _ in range(n)]
            return ('Dict.from(['+', '.join(f'({a[0]}, {b[0]})' for a,b in xs)+'])',10,lambda e:dict([(a[2](e),b[2](e)) for a,b in xs]))
        if k=='rec':
            xs=[(f,s.E(ft,env,min(d2,1),True,q_)) for f,ft in RECS[t[1]]]; r.shuffle(xs)
            def go(e):
                v={f:x[2](e) for f,x in xs}
                return Rec((f,v[f]) for f,_ in RECS[t[1]])
            return ('⟨'+', '.join(f'{f}: {x[0]}' for f,x in xs)+'⟩',10,go)
        if k=='sum':
            c,ts=r.choice(CASES[t[1]]); xs=[s.E(x,env,min(d2,1),True,q_) for x in ts]
            return (c+('('+', '.join(x[0] for x in xs)+')' if xs else ''),10,lambda e:(c,)+tuple([x[2](e) for x in xs]))
        if k=='R':
            if r.random()<.6: a=s.E(t[1],env,d2,known,q_); return (f'Ok({a[0]})',10,lambda e:('Ok',a[2](e)))
            en=r.choice(t[2]); a=s.E(('sum',en),env,d2,True,q_); return (f'Err({a[0]})',10,lambda e:('Err',a[2](e),en))
        raise Exception(t)
    def anyf(s,xs,b,x,e):
        r=False
        for y in xs[2](e):
            if b[2]({**e,x:y}): return True
        return False
    def call(s,f,env,d,q_):
        as_=[s.E(p,env,d-1,True,q_) for _,p in f[1]]
        fn=f[3]
        return (f'{f[0]}('+', '.join(a[0] for a in as_)+')',10,lambda e:fn(*[a[2](e) for a in as_]))
    # ---- patterns: (text, bindings, matcher(v)->dict or None)
    def P(s,t,d):
        r=s.r; c=r.random()
        if c<.2 or d==0:
            if r.random()<.3: return ('_',[],lambda v:{})
            n=s.name('m'); return (n,[(n,t)],lambda v:{n:v})
        def many(ps):
            def f(vs):
                o={}
                for p,v in zip(ps,vs):
                    m=p[2](v)
                    if m is None: return None
                    o.update(m)
                return o
            return f,sum([p[1] for p in ps],[])
        if t==I:
            if r.random()<.5: v=r.randint(-3,5); return (str(v),[],lambda x:{} if x==v else None)
            a=r.randint(-3,3); b=a+r.randint(1,20); inc=r.random()<.5
            return (f'{a}..{"=" if inc else "<"}{b}',[],lambda x:{} if a<=x and (x<=b if inc else x<b) else None)
        if t==S: v=r.choice(['','a','é','ab','x']); return (q(v),[],lambda x:{} if x==v else None)
        if t==B: v=r.random()<.5; return ('true' if v else 'false',[],lambda x:{} if x==v else None)
        k=t[0]
        if k=='O':
            if r.random()<.3: return ('None',[],lambda v:{} if v is None else None)
            p=s.P(t[1],d-1); return (f'Some({p[0]})',p[1],lambda v:None if v is None else p[2](v[0]))
        if k=='T':
            ps=[s.P(x,d-1) for x in t[1:]]; f,b=many(ps); return ('('+', '.join(p[0] for p in ps)+')',b,f)
        if k=='A':
            ps=[s.P(t[1],d-1) for _ in range(r.randint(0,3))]; f,b=many(ps)
            if r.random()<.45: return ('['+', '.join(p[0] for p in ps)+']',b,lambda v:f(v) if len(v)==len(ps) else None)
            i=r.randint(0,len(ps)); n=s.name('m'); un=r.random()<.3
            tx=[p[0] for p in ps]; tx.insert(i,'..'+('_' if un else n))
            def g(v):
                if len(v)<len(ps): return None
                k2=len(ps)-i; m=f(v[:i]+(v[-k2:] if k2 else []))
                if m is None: return None
                if not un: m[n]=v[i:len(v)-k2]
                return m
            return ('['+', '.join(tx)+']',b+([] if un else [(n,t)]),g)
        if k=='rec':
            fs=RECS[t[1]]; ps=[s.P(ft,d-1) for _,ft in fs]; f,b=many(ps)
            return ('⟨'+', '.join(f'{n}: {p[0]}' for (n,_),p in zip(fs,ps))+'⟩',b,lambda v:f([v[n] for n,_ in fs]))
        if k=='sum':
            c,ts=r.choice(CASES[t[1]]); ps=[s.P(x,d-1) for x in ts]; f,b=many(ps)
            return (c+('('+', '.join(p[0] for p in ps)+')' if ps else ''),b,lambda v:f(v[1:]) if v[0]==c else None)
        if k=='R':
            if r.random()<.5: p=s.P(t[1],d-1); return (f'Ok({p[0]})',p[1],lambda v:p[2](v[1]) if v[0]=='Ok' else None)
            en=r.choice(t[2]); 
            p=None
            while p is None or p[0][0]!='E': p=s.P(('sum',en),max(d-1,1))
            return (f'Err({p[0]})',p[1],lambda v:p[2](v[1]) if v[0]=='Err' and v[2]==en else None)
        return ('_',[],lambda v:{})
    # ---- blocks: (lines, fn); the lines are relative
    def Bl(s,t,env,d,q_):
        r=s.r; out=[]; steps=[]; env=list(env)
        for _ in range(r.randint(0,3)):
            t2=s.ty(2)
            if r.random()<.25 and t2[0] in('A','rec','O') or (q_ and r.random()<.1):
                pass
            n=s.name(); lines,f,typed=s.val(t2,env,d,q_)
            head=f'{n}: {tn(t2)} ←' 
            if len(lines)==1: out.append(f'{head} {lines[0]}')
            elif lines[0].startswith('match') : out.append(f'{head} {lines[0]}'); out+=lines[1:]
            else: out.append(head); out+=['  '+l for l in lines]
            steps.append((n,f)); env.append((n,t2))
        lines,f,_=s.val(t,env,d,q_); out+=lines
        def go(e):
            e=dict(e)
            for n,g in steps: e[n]=g(e)
            return f(e)
        return out,go
    def val(s,t,env,d,q_):
        r=s.r; c=r.random()
        if d<=0 or c<.45: a=s.E(t,env,2 if s.size<1500 else 0,True,q_); return [a[0]],a[2],False
        if c<.65:
            b=s.E(B,env,1,False,q_); l1,f1=s.Bl(t,env,d-1,q_); l2,f2=s.Bl(t,env,d-1,q_)
            out=([f'if {b[0]} then {l1[0]}'] if len(l1)==1 and not l1[0].startswith('match') else [f'if {b[0]} then']+['  '+l for l in l1])
            if len(l2)==1: out.append('else '+l2[0])
            else: out+=['else']+['  '+l for l in l2]
            return out,(lambda e:f1(e) if b[2](e) else f2(e)),False
        # match on a variable or an expression
        big=[x for x in env if x[1] not in(I,S,B)]
        if big and r.random()<.7: n,t2=r.choice(big); subj=(n,10,lambda e,n=n:e[n])
        elif r.random()<.4 and any(f[2][0]=='R' for f in s.funs):
            f=r.choice([f for f in s.funs if f[2][0]=='R']); t2=f[2]; subj=s.call(f,env,1,q_)
        else: t2=s.ty(2); subj=s.E(t2,env,1,False,q_)
        out=[f'match {subj[0]}']; arms=[]
        for i in range(r.randint(1,4)):
            p=s.P(t2,3); e2=env+p[1]; g=None
            if p[0]=='_' or (len(p[1])==1 and p[0]==p[1][0][0]) : 
                if r.random()<.7: continue
                g=s.E(B,e2,1,False,q_)
            elif r.random()<.3: g=s.E(B,e2,1,False,q_)
            l,f=s.Bl(t,e2,d-1,q_); arms.append((p,g,l,f))
        n=s.name('m'); l,f=s.Bl(t,env+[(n,t2)],d-1,q_); last=((n,[],lambda v:{n:v}),None,l,f)
        arms.append(last)
        for p,g,l,f in arms:
            h=f'  {p[0]}'+(f' if {s.par(g,3)}' if g else '')+' →'
            if len(l)==1: out.append(h+' '+l[0])
            else: out.append(h); out+=['    '+x for x in l]
        def go(e):
            v=subj[2](e)
            for p,g,l,f in arms:
                m=p[2](v)
                if m is None: continue
                e2={**e,**m}
                if g and not g[2](e2): continue
                return f(e2)
            raise Exception('no arm')
        return out,go,False
    def program(s):
        s.types(); r=s.r; src=[]
        for n,fs in RECS.items(): src.append(f'type {n} ← ⟨'+', '.join(f'{f}: {tn(t)}' for f,t in fs)+'⟩')
        for n,cs in CASES.items(): src.append(f'type {n} ← '+' | '.join(c+('('+', '.join(tn(t) for t in ts)+')' if ts else '') for c,ts in cs))
        main=[]
        for i in range(r.randint(5,9)):
            s.size=0
            ps=[(s.name('a'),s.ty(2)) for _ in range(r.randint(1,3))]
            t=s.ty(2); q_=None
            if r.random()<.45: q_=tuple(sorted(r.sample(['E0','E1','E2'],r.choice([1,1,2,3])))); t=res(t,q_)
            rec=r.random()<.35; name=f'f{i}'
            fuel=s.name('n')
            env=list(ps)+([(fuel,I)] if rec else [])
            args=ps+([(fuel,I)] if rec else [])
            holder=[None]
            def fn(*vs,holder=holder,args=args,cnt=[0]):
                STEP[0]+=1
                if STEP[0]>20000: raise Big()
                try: return holder[0]({n:v for (n,_),v in zip(args,vs)})
                except Ret as x: return x.args[0]
            head=f'{name}('+', '.join(f'{n}: {tn(x)}' for n,x in args)+f') → {tn(t)} ←'
            if rec:
                bl,bf=s.Bl(t,ps,1,q_)
                # itself with changed arguments, in tail position or not
                as_=[s.E(p,ps,2,True,q_) for _,p in ps]
                c=f'{name}('+', '.join([a[0] for a in as_]+[f'{fuel} - 1'])+')'
                cf=lambda e,as_=as_,fn=fn,fuel=fuel:fn(*[a[2](e) for a in as_],e[fuel]-1)
                if r.random()<.5: l2=[c]; f2=cf
                else:
                    m=s.name('w'); l3,f3=s.Bl(t,ps+[(m,t)],1,q_); l2=[f'{m} ← {c}']+l3; f2=lambda e,m=m,cf=cf,f3=f3:f3({**e,m:cf(e)})
                body=[f'if {fuel} ≤ 0 then']+['  '+l for l in bl]+['else']+['  '+l for l in l2]
                holder[0]=lambda e,bf=bf,f2=f2,fuel=fuel:bf(e) if e[fuel]<=0 else f2(e)
            else:
                body,holder[0]=s.Bl(t,env,3,q_)
            src.append(''); src.append(head); src+=['  '+l for l in body]
            f=(name,args if not rec else ps,t,(lambda *v,fn=fn:fn(*v)) if not rec else None)
            if rec:
                # others call it through a function that gives the number of rounds
                k=r.randint(0,5); src.append(''); src.append(f'{name}r('+', '.join(f'{n}: {tn(x)}' for n,x in ps)+f') → {tn(t)} ← {name}('+', '.join([n for n,_ in ps]+[str(k)])+')')
                f=(name+'r',ps,t,lambda *v,fn=fn,k=k:fn(*v,k))
            s.funs.append(f)
            for _ in range(2):
                as_=[s.E(p,[],1,True,None) for _,p in ps]
                main.append((f'{f[0]}('+', '.join(a[0] for a in as_)+')',t,lambda f=f,as_=as_:f[3](*[a[2]({}) for a in as_])))
        src.append(''); src.append('main(input: String) → String ←'); 
        for i,(c,t,_) in enumerate(main): src.append(f'  o{i} ← {c}')
        src.append('  join(['+', '.join(f'f"{{o{i}}}"' for i in range(len(main)))+'], "\\n")')
        STEP[0]=0
        try: want='\n'.join(show(t,g()) for _,t,g in main)
        except Big: want=None
        return '\n'.join(src)+'\n',want
STEP=[0]
import signal
def late(*a): raise Big()
signal.signal(signal.SIGALRM,late)
def lim():
    resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30)); resource.setrlimit(resource.RLIMIT_CPU,(10,10)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def sh(c,**e): 
    try: r=subprocess.run(c,stdin=subprocess.DEVNULL,capture_output=True,env=dict(ENV,**e),preexec_fn=lim,timeout=60)
    except subprocess.TimeoutExpired: return ('TIMEOUT','','')
    return r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')
def one(a):
    seed,src,want=a
    f=f'{D}/s{seed}.tes'; open(f,'w').write(src)
    r=sh([T,'build',f,'-o',f'{D}/s{seed}'])
    if r[0]: return seed,'REFUSED '+r[2][:400]
    try:
        r=sh([f'{D}/s{seed}'])
        if r[:2]!=(0,want): return seed,f'WRONG {r[0]} {r[2][:200]}\n'+firstdiff(want,r[1])
        r=sh([f'{D}/s{seed}'],TESSERA_CHECK='1')
        if r[:2]!=(0,want) or r[2]: return seed,f'CHECKED {r[0]} {r[2][:300]}'
    finally:
        if os.path.exists(f'{D}/s{seed}'): os.remove(f'{D}/s{seed}')
    os.remove(f); return seed,None
def firstdiff(a,b):
    for i,(x,y) in enumerate(zip(a.split('\n'),b.split('\n'))):
        if x!=y: return f'  line {i}\n  want {x[:300]}\n  got  {y[:300]}'
    return f'  lengths {len(a)} {len(b)}'
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    resource.setrlimit(resource.RLIMIT_AS,(3<<30,3<<30))
    a,n=int(sys.argv[1]),int(sys.argv[2]); jobs=[]; skipped=0
    for sd in range(a,a+n):
        signal.setitimer(signal.ITIMER_REAL,1.0)
        try:
            src,want=G(sd).program(); signal.setitimer(signal.ITIMER_REAL,0)
        except (RecursionError,Big,MemoryError):
            signal.setitimer(signal.ITIMER_REAL,0); skipped+=1; continue
        if want is None or len(want)>200000: skipped+=1; continue
        jobs.append((sd,src,want))
    bad=0; kinds={}
    with ThreadPoolExecutor(int(sys.argv[3]) if len(sys.argv)>3 else 6) as ex:
        for sd,why in ex.map(one,jobs):
            if why:
                bad+=1; k=why.split(':',4)[-1][:60] if why.startswith('REF') else why[:12]
                kinds[k]=kinds.get(k,0)+1
                if kinds[k]<=2: print('--',sd,why)
    print(len(jobs),'programs,',skipped,'skipped,',bad,'bad',kinds)
