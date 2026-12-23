"""Example 9.87 (a): number of elements and orbit of the mark, by the program twist_chk.py of version 24. usage: ex700.py"""
import sys,os;sys.argv=['x','ex'];os.chdir('../v24');sys.path.insert(0,'.')
exec(open('twist_chk.py').read().split("def run(")[0])
from collections import Counter
W=(40,)*3+(44,51)+(60,)*3+(69,76,980,1000,1005,1025);y=(120,180,1056,1060,1065,1069);c,x,e=60,44,76
p=P(W,y);W0=T((Counter(W)-Counter((c,c,c,x,e))).elements());K=core(c,x,e)
nm={q:T(K[q]+W0) for q in 'mab'};t=T(K['t']+W0);print('elements',p.n,'orbit of the mark',orbit(p,t,nm['m'],nm.values()))
