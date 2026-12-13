import json,sys,time
from a_posets import bits,face_counts

def contractible(u,d,act):
 if not act:return None
 cert=[]
 while act&(act-1):
  changed=False
  for i in list(bits(act)):
   lo=d[i]&act;hi=u[i]&act
   if lo:
    j=lo.bit_length()-1
    if lo&~(d[j]|1<<j)==0:cert.append((i,j,'down'));act^=1<<i;changed=True;continue
   if hi:
    j=(hi&-hi).bit_length()-1
    if hi&~(u[j]|1<<j)==0:cert.append((i,j,'up'));act^=1<<i;changed=True
  if not changed:return None
 return cert
for key in sys.argv[1:]:
 t=time.monotonic();data=json.load(open('a_poset_'+key+'.json'));u=list(map(int,data['up']));d=list(map(int,data['down']));act=int(data['active']);cert=[]
 while True:
  changed=False
  for i in list(bits(act)):
   for direction,link in [('down',d[i]&act),('up',u[i]&act)]:
    c=contractible(u,d,link)
    if c is not None:
     cert.append(dict(vertex=i,direction=direction,link_certificate=c));act^=1<<i;changed=True;break
  if not changed:break
 print(key,'core',bin(act).count('1'),'faces',face_counts(u,act),'seconds',time.monotonic()-t,flush=True)
 data['weak_certificate']=cert;data['active']=str(act);data['result']['fvector']=face_counts(u,act)
 json.dump(data,open('a_poset_'+key+'w.json','w'))
 vs=list(bits(act));idx={x:i for i,x in enumerate(vs)}
 with open('a_core_'+key+'w.txt','w') as f:
  f.write(str(len(vs))+' '+str(len(data['result']['fvector']))+'\n')
  for x in vs:
   ns=[idx[y] for y in bits(u[x]&act)];f.write(str(len(ns))+' '+' '.join(map(str,ns))+'\n')
