from Echeck import E_B, E_C
for lam in [(2,2,2,2),(6,2),(4,2,2),(3,3,2),(5,3),(4,4)]:
    b=E_B(lam); c=E_C(lam); print(lam,b,c,"OK" if b==c else "MISMATCH",flush=True)
