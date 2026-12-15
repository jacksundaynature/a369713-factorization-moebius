import sys
from Echeck import E_B, E_C, partitions
n=int(sys.argv[1])
for lam in partitions(n):
    if len(lam)<2: continue
    b=E_B(lam); c=E_C(lam); print(n,lam,b,c,"OK" if b==c else "MISMATCH",flush=True)
