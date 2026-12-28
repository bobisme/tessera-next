import subprocess,time,os,resource
os.chdir('/tmp/opencode/fresh1/a')
T='../copy/_build/default/bin/main.exe'
M='main(input: String) → String ← '
W='w(x: a) → a ← x\ng(x: I64) → I64 ← x\n'
def nest(pre,core,post): return lambda n: pre*n+core+post*n
K={
 'own generic w(..)':nest('w(','1',')'),
 'own plain g(..)':nest('g(','1',')'),
 'insert':lambda n:'length('+'insert('*n+'Dict.from([("a", 1)])'+', "b", 2)'*n+')',
 'getOr':lambda n:'getOr('*n+'Some(1)'+', 1)'*0+', 1)'*n if n==1 else 'getOr(Some('*n+'1'+'), 1)'*n,
 'map':lambda n:'map('*n+'[1]'+', x ↦ x)'*n,
 'map in lambda':lambda n:''.join(f'sum(map([1], x{i} ↦ ' for i in range(n))+'1'+'))'*n,
 'pipeline map':lambda n:'[1]'+' → map(x ↦ x + 1)'*n,
 'Some':lambda n:'getOr(Some(1), '*0+'Some('*n+'1'+')'*n,
 'array':nest('[','1',']'),
 'spread':nest('[..','[1]',']'),
 'if':nest('(if true then 1 else ','1',')'),
 'okOr':lambda n:'okOr('*n+'Some(1)'+', "x")'*n,
 'f-text':nest('f"{','1','}"'),
 'sum':lambda n:'sum(['*n+'1'+'])'*n,
 'filter':lambda n:'filter('*n+'[1]'+', x ↦ x > 0)'*n,
}
for k,f in K.items():
    out=[]
    for n in (5,10,14,16,18,20,22):
        s=f(n); s=s if s.startswith('f"') else 'f"{'+s+'}"'
        open('f/nest.tes','w').write(W+M+s)
        t=time.time()
        r=subprocess.run([T,'check','f/nest.tes'],capture_output=True,preexec_fn=lambda:(resource.setrlimit(resource.RLIMIT_CPU,(10,10)),resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30))))
        d=time.time()-t; out.append(f'{n}:{d:.2f}'+('' if r.returncode==0 else f'(exit {r.returncode} {r.stderr.decode()[:90] if r.returncode==1 else ""})'))
        if d>9 or r.returncode: break
    print(k,' '.join(out))
