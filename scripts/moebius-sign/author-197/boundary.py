"""Verify the finite case distinction; the universal proof is given in the answer."""
import json
def shapes(n,hi=None):
 if not n:yield ();return
 for a in range(min(n,hi or n),1,-1):
  for t in shapes(n-a,a):yield (a,)+t
def contains(s,t):return len(s)>=len(t) and all(a>=b for a,b in zip(s,t))
A=[(5,5),(3,3,3,3),(6,3,3),(7,3,2),(8,2,2),(12,2),(5,4,4,2),(20,)]
B=[(5,5),(3,3,3,3),(6,3,3),(7,3,2),(8,2,2),(13,4)]
count=0
for n in range(2,51):
 for s in shapes(n):
  k=len(s);m=k
  pa=any(contains(t,s) for t in [(19,),(11,4),(5,4,4),(7,)+(2,)*m,(6,4)+(2,)*m,(5,4,3)+(2,)*m,(4,4,4)+(2,)*m])
  pb=k==1 or (k==2 and s[1]<=3) or any(contains(t,s) for t in [(12,4),(7,)+(2,)*m,(6,4)+(2,)*m,(5,4,4)+(2,)*m])
  assert pa==(not any(contains(s,t) for t in A)),(s,'A')
  assert pb==(not any(contains(s,t) for t in B)),(s,'B')
  count+=1
json.dump(dict(status='PASS',core_shapes_through_50=count),open('boundary_verification.json','w'),indent=2)
print('BOUNDARY PASS',count)
