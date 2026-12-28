"""Expected results were worked out from the task (by hand or by the Python here), not from the compiler.
cases.py [NAME-PREFIX]: check, test, build, run in every way, compare."""
import subprocess, os, sys, resource, random, math
os.chdir('/tmp/opencode/fresh1/p')
os.makedirs('d',exist_ok=True); os.makedirs('b',exist_ok=True)
env=dict(os.environ,XDG_CACHE_HOME='/tmp/opencode/fresh1/cache',TMPDIR='/tmp/opencode/fresh1/tmp')
os.makedirs(env['TMPDIR'],exist_ok=True)
T='/tmp/opencode/fresh1/copy/_build/default/bin/main.exe'
def lim():
    resource.setrlimit(resource.RLIMIT_AS,(2<<30,2<<30)); resource.setrlimit(resource.RLIMIT_CPU,(10,10)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def sh(cmd,inp='',**e):
    r=subprocess.run(cmd,input=inp.encode(),capture_output=True,env=dict(env,**e),preexec_fn=lim,timeout=60)
    return r.returncode,r.stdout.decode(),r.stderr.decode()
F={}
def w(n,t): open('d/'+n,'w').write(t); return 'd/'+n
C=[]
def c(p,args=(),inp='',out='',err='',code=0): C.append((p,list(args),inp,out,err,code))

a=w('a.txt',"one two\n  three é日🙂\n\nlast"); e=w('empty.txt','')
def wc(t): return (len([x for x in t.split('\n')])-(1 if t.endswith('\n') or t=='' else 0), len(t.split()), len(t))
ta=open(a).read()
r=lambda n,x:''.join('%6d'%k for k in x)+' '+n
c('01',[a,e],out='\n'.join([r(a,wc(ta)),r(e,(0,0,0)),r('total',wc(ta))])+'\n')
c('01',[],err='usage: wc FILE...\n',code=2)
c('01',[a,'d/nope'],err='d/nope: NotFound\n',code=1)
random.seed(1)
ws=[random.choice('ab cd ef é zz Z 0 x yy'.split()) for _ in range(300)]
b=w('b.txt','\n'.join(' '.join(ws[i:i+7]) for i in range(0,300,7)))
cnt={}
for x in ws: cnt[x]=cnt.get(x,0)+1
top=sorted(cnt.items(),key=lambda p:(-p[1],p[0]))
c('02',[b,'3'],out=''.join('%4d %s\n'%(n,x) for x,n in top[:3]))
c('02',[b],out=''.join('%4d %s\n'%(n,x) for x,n in top))
c('02',[b,'0'],err='not a count: 0\n',code=2); c('02',[e],err='no words\n',code=1)
c('02',['d/no'],err='no such file\n',code=1); c('02',['d'],err='Failed("Is a directory")\n',code=1); c('02',[],err='usage: topwords FILE [COUNT]\n',code=2)
c('03',inp='food 4000\nfun 1000\n\nfood 1500\nrent 3500\n',out='food......    55.00  55.0%  over by 5.00\nfun.......    10.00  10.0%\nrent......    35.00  35.0%\n')
c('03',inp='food 1\n\nfun 1 2',out='error: line 3: wanted 2 fields, found 3\n'); c('03',inp='x -3',out='error: line 1: negative: -3\n'); c('03',out='nothing spent\n'); c('03',inp='\n \n',out='nothing spent\n')
c('04',inp='ann 90 95\nbob\ncy 70 71 71\ndee 92 93',out='ann        92.50 A\ndee        92.50 A\ncy         70.67 C\nbob       absent\n--\nA: 2\nC: 1')
c('04',inp='ann 101',out='ann: score 101 out of range'); c('04',inp='ann 99999999999999999999',out='ann: huge score'); c('04',inp='ann 1 x2',out='ann: bad score x2'); c('04',inp='a 1\n\n',out='empty line')
c('05','3 4 + 2 x'.split(),out='14\n'); c('05','-7 2 /'.split(),out='-4\n'); c('05','1 0 /'.split(),err='division by zero\n',code=3); c('05',[],err='usage: rpn TOKENS\n',code=2)
c('05','1 2'.split(),err='Left(2)\n',code=1); c('05','1 +'.split(),err='Underflow("+")\n',code=1); c('05','1 2 "'.split(),err='Unknown("\\"")\n',code=1)
c('06',inp='add buy  milk\nadd call bob\nadd x\ndone 2\ndrop 1\n',out='[x] 2 call bob\n[ ] 3 x\n1 open'); c('06',inp='done 4',out='no item 4'); c('06',inp='add a\nadd',out='what is "add"?'); c('06',out='0 open'); c('06',inp='done x',out='what is "done x"?')
c('07',[w('l1','deposit ann 100\ntransfer ann bob 30\ndeposit ann 5\ntransfer ann ann 75')],out='ann 150\nbob 30\n')
C.pop() # see below: a transfer to oneself: paid=0, then +75 = 75
c('07',['d/l1'],out='ann 75\nbob 30\n')
c('07',[w('l2','deposit ann 1\nfoo')],err='d/l2:2: bad line\n',code=3); c('07',[w('l3','deposit ann 1\ntransfer ann b 5')],err='ann lacks 4\n',code=4); c('07',[w('l4','transfer q b 5')],err='who is q?\n',code=5)
c('07',['d/none'],err='d/none: NotFound\n',code=1); c('07',['a','b'],err='usage: ledger FILE\n',code=2)
open('d/bad','wb').write(b'a\xff\xfe b'); c('07',['d/bad'],err='d/bad: InvalidText\n',code=1)
c('08',inp='+ nut 9\n+ bolt 3\n- nut 7\n- bolt 1\n+ cap 1\n',out='3 items\norder bolt (have 2, sold 1)\norder nut (have 2, sold 7)'); c('08',inp='+ a 1\n- a 2',out='a: only 1 left'); c('08',inp='* a 1',out='unknown sign *'); c('08',inp='+ a b',out='a: NotANumber'); c('08',inp='+ a',out='bad line: + a')
c('09',inp='1 2 3\n4 5 -6\n',out='    1    4\n    2    5\n    3   -6\nrows [6, 3]\ncolumns [5, 7, -3]\n'); c('09',inp='1 2\n3',out='row 2 has another length\n'); c('09',inp='1 z',out='z?\n'); c('09',out='empty\n')
c('10',inp='1 5 9 25 21 40',out='    0-9 ███ 3\n  10-19\n  20-29 ██ 2\n  30-39\n  40-49 █ 1'); c('10',inp='1 a',out='only numbers, please'); c('10',inp='-1',out='nothing below 0'); c('10',inp='9999999999999999999',out='too large')
c('11',inp='app lib util\nlib util\n\nutil base\nbase\n',out='base\nutil\nlib\napp'); c('11',inp='a b\nb c\nc b',out='cycle: a -> b -> c -> b')
g=w('g','a b\nb c\nc d\na e\ne d\nx y\n'); c('12',[g,'a','d'],out='a > e > d (2)\n'); c('12',[g,'a','x'],err='no way from a to x\n',code=1); c('12',[g,'a','a'],out='a (0)\n'); c('12',[a,'a','x'],err='line 3: ""\n',code=3); c('12',['q','a','b'],err='q: NotFound\n',code=4); c('12',[],err='usage: route FILE FROM TO\n',code=2)
c('13',[w('c1','# hi\nname = web\nport = 99\ndebug = yes\nhosts = a b "c"\n')],out='web on 99, debug: ["a", "b", "\\"c\\""]\n⟨name: "web", port: 99, debug: true, hosts: ["a", "b", "\\"c\\""]⟩\n')
c('13',[w('c2','name = a b')],err='d/c2: Value(1, "name")\n',code=1); c('13',[w('c3','color = a b')],err='d/c3: Unknown(1, "color")\n',code=1); c('13',['d/c4'],err='d/c4: NotFound\n',code=1); c('13',[e],err='d/empty.txt: Missing("name")\n',code=1)
def fac(n):
    o=[];d=2
    while d*d<=n:
        k=0
        while n%d==0: n//=d;k+=1
        if k:o.append(f'{d}^{k}' if k>1 else f'{d}')
        d+=1
    if n>1:o.append(str(n))
    return ' × '.join(o)
c('14',['360'],out=f'360 = {fac(360)}\n72 primes\n'); c('14',['1'],out='1 = \n0 primes\n'); c('14',['999999000001'],out=f'999999000001 = {fac(999999000001)}\n'); c('14',['100000'],out='100000 = 2^5 × 5^5\n9592 primes\n'); c('14',['x'],err='x is not a number\n',code=3); c('14',['9223372036854775808'],err='9223372036854775808 is too large\n',code=3); c('14',['-9'],err='from 1\n',code=3)
c('15',inp='+ 1 * x 3\n* 1 + 0 y\n+ 1\n1 2 3\n\n+ 2 3',out='(1 + x·3) = 16\nNoValue("y")\nEndsEarly\nTooMuch(["2", "3"])\nEndsEarly\n5 = 5')
c('16',inp='1 INFO start\nfoo\n4 WARN hm hm\n20 ERROR it  broke\n21 WARNING w\n22 INFO',out='5 entries, 1 skipped, longest gap 16 s\nError: 1\nWarning: 2\nInfo: 2\n! 20 it broke')
c('17',['1994','4','3999'],out='MCMXCIV IV MMMCMXCIX\n'); c('17',['0'],err='Range(0)\n',code=1); c('17',['1','q'],err='Bad("q")\n',code=1)
import calendar
def cal(y,m):
    ls=calendar.TextCalendar(0).formatmonth(y,m).split('\n')[1:]
    return '\n'.join(l.rstrip() for l in ls if l.strip())+'\n'
for y,m in((2026,12),(2024,2),(2021,2),(1999,8)): c('18',[str(y),str(m)],out=cal(y,m))
c('18',['2020','13'],err='usage: calendar YEAR MONTH\n',code=2)
def life(g):
    R=len(g)
    at=lambda i,j: 0<=i<R and 0<=j<len(g[i]) and g[i][j]=='#'
    n=lambda i,j: sum(at(i+a,j+b) for a in(-1,0,1) for b in(-1,0,1) if a or b)
    return [[('#' if n(i,j)==3 or (n(i,j)==2 and at(i,j)) else '.') for j in range(len(g[i]))] for i in range(R)]
G=[[random.choice('.#') for _ in range(12)] for _ in range(9)]
H=G
for _ in range(3): H=life(H)
j=lambda G:'\n'.join(' '.join(r) for r in G)
c('19',inp=j(G)+'\n',out=j(H)); c('19',inp='. x',out='bad cell x')
c('20',inp='10 9 1 5 5 7 2 10 10 10 9 0 8 2 9 1 10\n10 10 10 10 10 10 10 10 10 10 10 10\n1 2\n5 6\na\n'+'0 '*21,out='game 1: 187\ngame 2: 300\ngame 3: Unfinished\ngame 4: 11 pins\ngame 5: NotANumber\ngame 6: ExtraRolls(1)')
c('21',[w('t1','name qty city\napple 5 Köln\nfig 120 Rome\nx')],out='name  | qty | city\n------+-----+-----\napple |   5 | Köln\nfig   | 120 | Rome\nx    \n')
C.pop(); c('21',['d/t1'],out='name  | qty | city\n------+-----+-----\napple |   5 | Köln\nfig   | 120 | Rome\nx    \n')
c('21',[e],out='\n'); c('21',['d/zz'],err='NotFound\n',code=1)
c('22',[w('o','a\nb\nc\nd\n'),w('n','a\nc\nx\nd\ne\n')],out='  a\n- b\n  c\n+ x\n  d\n+ e\n',code=1); c('22',['d/o','d/o'],out='  a\n  b\n  c\n  d\n')
c('23',inp='a\na\nb\na\na\n',out='   2 a\n   1 b\n   2 a\nlongest: a (2)'); c('23',out='no lines')
c('24',inp='push 5\nlabel top\ndup\nprint\npush 1\nsub\ndup\njnz top\npop'.replace('\npop',''),out='5\n4\n3\n2\n1\n'); c('24',inp='push 1\nlabel a\npush 1\njnz a',out='stopped: OutOfFuel\n'); c('24',inp='add',out='stopped: Empty(1)\n'); c('24',inp='jnz q',out='does not compile: NoLabel("q")\n'); c('24',inp='push\n',out='does not compile: BadOp(0, "push")\n')

only=sys.argv[1] if len(sys.argv)>1 else ''
bad=0;n=0
for f in sorted(x for x in os.listdir('.') if x.endswith('.tes') and x[0].isdigit() and x.startswith(only)):
    k=f[:2]
    r1=sh([T,'check',f])
    if r1[0]: print('CHECK',f,r1[2]); bad+=1; continue
    src=open(f).read()
    if '\ntest ' in src or '\nproperty ' in src:
        r2=sh([T,'test',f]); 
        if r2[0]: print('TEST',f,r2); bad+=1
        r2=sh([T,'test',f],TESSERA_CHECK='1')
        if r2[0]: print('TESTCHECK',f,r2); bad+=1
    r3=sh([T,'build',f,'-o','b/'+k])
    if r3[0]: print('BUILD',f,r3); bad+=1; continue
    first=True
    for p,args,inp,out,err,code in C:
        if p!=k: continue
        n+=1
        want=(code,out,err)
        got=sh(['b/'+k,*args],inp)
        # a line at the end without spaces is all that differs? No excuses: compare exactly.
        if got!=want: print('DIFF',f,args,repr(inp),'\n  want',want,'\n  got ',got); bad+=1
        g2=sh(['b/'+k,*args],inp,TESSERA_CHECK='1')
        if (g2[0],g2[1])!=want[:2] or not g2[2].startswith(want[2]) or 'leak' in g2[2]: print('CHECKED',f,args,g2); bad+=1
        if first:
            first=False
            g3=sh([T,'run',f,*(['--',*args] if args else [])],inp)
            if g3!=want: print('RUN',f,args,g3); bad+=1
print(n,'cases',bad,'bad')
