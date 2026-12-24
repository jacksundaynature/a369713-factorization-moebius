"""Compares the two programs for Section 7.3: reads ../output/graded.txt and ../output/second.txt (all p_i and A_i, k=3..10),
and checks both against ../output/signed_levels.txt and ../output/abs_chain.txt for k<=8."""
import ast, os, re
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "output")
rd = lambda n: open(os.path.join(out, n + ".txt")).read()
def parse(t):
    return {int(k): (ast.literal_eval(p), ast.literal_eval(a))
            for k, p, a in re.findall(r"^k=(\d+) .*?p_i\s+(\[.*?\]).*?A_i\s+(\[.*?\])", t, re.S | re.M)}
G, S = parse(rd("graded")), parse(rd("second"))
nu = {int(k): int(v) for k, v in re.findall(r"^k=(\d+) nu=(-?\d+)", rd("graded"), re.M)}
sl = {int(k): ast.literal_eval(c) for k, c in re.findall(r"\((\d+), \d+\) w =.*?changes: (\[.*?\])", rd("signed_levels"))}
ac = {int(k): int(a) for k, a in re.findall(r"\((\d+), \d+\) nu = -?\d+  A = (\d+)", rd("abs_chain"))}
assert sorted(G) == sorted(S) == list(range(3, 11))
bad = 0
for k in range(3, 11):
    p, a = G[k]; ok = [G[k] == S[k], sum(p) == nu[k]]
    if k <= 8: ok += [sl[k] == p, ac[k] == sum(a)]
    bad += not all(ok); P = sum(map(abs, p))
    print("k=%d nu=%d sum|p_i|=%d A=%d  sum|p_i|/A=%.2e  |nu|/sum|p_i|=%.2e  agree: %s" % (k, nu[k], P, sum(a), P / sum(a), abs(nu[k]) / P, all(ok)))
print("values of k with a disagreement:", bad)
raise SystemExit(bad)
