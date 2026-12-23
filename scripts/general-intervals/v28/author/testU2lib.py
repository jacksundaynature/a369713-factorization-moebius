from combo import *
def U1(P,U):
    c=Counter(U)
    for R in P.R:
        r=Counter(R)
        if not c-r:
            if any(overlap(C,E) for C in (r-c).elements() for E in U): return False
        elif any(overlap(C,E) for C in R for E in U): return False
    return True
