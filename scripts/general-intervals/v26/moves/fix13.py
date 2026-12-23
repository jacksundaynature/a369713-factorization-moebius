"""faithful integer forms of the 13 split sets of the rank-seven sample"""
import pickle,glob
from strict import *
prs=[pr for f in sorted(glob.glob('inputs/r7test_*.pkl')) for pr,*_ in pickle.load(open(f,'rb'))]
need={n for p in prs for n in p};st={}
for i,l in enumerate(open('inputs/rank7_reps.txt'),1):
    if i in need: st[i]=l
o=[(p[0],integer(st[p[0]],7),integer(st[p[1]],7)) for p in prs];pickle.dump(o,open('L13.pkl','wb'));print(len(o));[print(*x) for x in o]
