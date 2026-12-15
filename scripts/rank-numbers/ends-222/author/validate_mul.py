"""Check D_m = f_m^2 - f_{m-1} f_{m+1} at random class vectors e with many colours,
evaluating the f's directly (independent of the product expansion)."""
import json, random
from top import f_coeffs, evaluate
random.seed(222)
for m in (1, 2, 3):
    T = 2*m+2
    F = {mm: (f_coeffs(mm, T) if mm > 0 else {tuple([0]*T): 1}) for mm in (m-1, m, m+1)}
    D = {tuple(eval(k)): v for k, v in json.load(open(f"D_m{m}.json")).items()}
    bad = 0
    for _ in range(300):
        e = [random.randint(0, 6) for _ in range(T)]
        lhs = evaluate(D, e)
        rhs = evaluate(F[m], e)**2 - evaluate(F[m-1], e)*evaluate(F[m+1], e)
        bad += lhs != rhs
    print("m", m, "random class vectors 300, mismatches", bad)
