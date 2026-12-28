import sys
cur=None
for a in sys.argv[1:]:
    for l in open(a):
        if l.startswith('@@@ '): cur=open(l[4:].strip(),'w')
        else: cur.write(l)
if cur: cur.close()
