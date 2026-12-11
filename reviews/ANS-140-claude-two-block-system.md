ANS-140 — Is there a closed recursive system for the lower-interval Möbius values m(x)? (orbit model, obstruction, size of the correction)

Written 2026-12-11 (JST from `date`; work 22:00-22:10). Folder: working folder, not published. No Lean, git or outward
writes; every run < 15 s, `nice -n 15`.

Notation. n = a+b, G = S_a x S_b, V(a,b) = Π_n/G. For x = {u_1,...,u_k} in V, m(x) = μ_V(0̂,x) (depends only on x);
ν(u) = m({u}). N(x,y) = Σ ν(a,b) x^a y^b. PE/PLog = plethystic exp/log in two variables
(PE[F] = exp Σ_k F(x^k,y^k)/k). mc(n,k) = multichoose = C(n+k-1,k) (also for negative n).

## Summary
1. **PROVED (modulo two classical theorems, numerically checked n ≤ 8): the orbit model closes exactly.**
   PL(a,b) := [x^a y^b] PLog(1+x+y) = χ̃( Δ(Π̄_n) / G ), the reduced Euler characteristic of the *orbit space*.
   Equivalently PE[Σ PL(u) t^u] = 1+x+y. And **ν(a,b) − PL(a,b) = Σ_c (−1)^{dim c} (1 − r(c))**, the sum over chains c
   of V̄(a,b), r(c) = number of G-orbits of lifts of c to Π̄_n. So the whole difficulty is the chains with several
   inequivalent lifts. |PL(a,b)| ≤ C(n,a)/n·(1+o(1)) ≤ 2^n.
2. **No closed equation in ν alone (PROVED by two small computations): m is not a function of the ν-values of the
   blocks.** m({(3,1),(2,1)}) = −2 but m({(3,1),(1,2)}) = −1, while ν(2,1) = ν(1,2) = 1 (and ν(3,1) = −1).
   Checked twice: brute Möbius (`mtab.py`) and integral homology of the lower intervals with the independent ANS-137
   script (H̃_3 = Z^2 resp. Z). So no identity Σ_x m(x)t^x = Φ[N] with Φ built blockwise from ν (product, PE, any
   function of the multiset of ν(u_i)) holds.
3. **The correction is not small (numerical, a+b ≤ 15).** Against the PE model the defect is of the same size as ν on
   and near the diagonal; against the orbit model PL, the correction dominates on rows (PL is polynomial in a for fixed b,
   ν is exponential). Neither is a perturbation.
4. **PROVED (reformulation):** |ν(a,b)| ≤ A^{a+b} for some A ⟺ the defect series D := PE[N] − (1+x+y) has exponentially
   bounded coefficients ⟺ |ν − PL| exponentially bounded. (Moves the problem, does not solve it.)

## 1. The orbit model
**Structure of lower intervals (PROVED, elementary).** Fix a set partition π of type x. Then [0̂,x]_V =
[0̂,π]/~ where σ ~ σ' iff σ' = gσ for some g ∈ G (g need not stabilise π). If ~ were the Stab(π)-orbit relation the
interval would be ∏_u Sym^{k_u}([0̂,u]) (product over distinct block types). Two separate failures:
(O1) *cross identification*: g ∉ Stab(π) can identify two refinements of π. First instance x = {(3,1),(2,1)}
(Q = {(2,1),(2,0),(1,0),(0,1)} ≤ x in two non-equivalent ways: (2,1)+(1,0) → (3,1), (2,0)+(0,1) → (2,1); or
(2,1) → (2,1), (2,0)+(1,0)+(0,1) → (3,1). The two lifts of Q below π are G-equivalent but not Stab(π)-equivalent.)
(O2) even μ(Sym^k P) is not a function of μ(P): random bounded posets, k = 2,3: 19 mismatches with mc(μ(P),k) in 600
trials (`sym.py`; e.g. P with relations {14,15,23,24,25,35} on 1..5: μ(P) = −1, μ(Sym^2 P) = 1, mc = 0).
Both (O1) and (O2) are where the poset quotient differs from the topological orbit space.

**Orbit-space identity (PROVED given classical facts).**
(i) G acts on Δ(Π̄_n); an element fixing a chain fixes it pointwise (rank is preserved), so Δ/G is a Δ-complex whose
cells are the G-orbits of chains: χ̃(Δ/G) = −1 + Σ_{d≥0} (−1)^d #orbits of d-chains.
(ii) H̃_*(Δ/G; Q) ≅ H̃_*(Δ; Q)^G (finite group, transfer).
(iii) H̃_*(Π̄_n; Q) is concentrated in degree n−3 and ≅ sgn ⊗ Lie_n as an S_n-module (Stanley, Hanlon, Barcelo);
ch(Lie_n) = (1/n) Σ_{d|n} μ(d) p_d^{n/d}.
Hence χ̃(Δ/G) = (−1)^{n−1} ⟨sgn⊗Lie_n, h_a h_b⟩ = (−1)^{n−1} [x^a y^b] (ω Lie_n)(x,y). With ω p_d = (−1)^{d−1} p_d
and n = dk the sign is (−1)^{dk−1}(−1)^{(d−1)k} = (−1)^{k−1}, so summing over n:
Σ_d μ(d)/d Σ_k (−1)^{k−1} p_d^k / k = Σ_d μ(d)/d log(1 + x^d + y^d) = PLog(1+x+y). ∎
Numerical check (`orbit.py`, Burnside with μ of the fixed sublattices Π_n^g): orbit χ̃ = PL for all a+b ≤ 8. PL = ν
for b ≤ 1, (a,2) with a ≤ 4, (3,3),(4,3),(4,4),(6,4); first difference (5,2): ν = 4, PL = 3.
**Chain formula (PROVED).** Hall's theorem: ν = −1 + Σ_d (−1)^d #(d-chains of V̄). The map (G-orbits of chains of
Π̄_n) → (chains of V̄) is dimension-preserving and surjective (lift from the top down: if y_{i} < y_{i+1} and σ_{i+1}
lifts y_{i+1}, some lift τ ≤ gσ_{i+1}, then g^{-1}τ ≤ σ_{i+1}). Subtracting (i) gives ν − PL = Σ_c (−1)^{dim c}(1 − r(c)).
Vertices always have r = 1; the first r ≥ 2 occur on edges (O1-type pairs y < x).

## 2. Why no functional equation for N
The only exact identity is Σ_{x ∈ V(a,b)} m(x) = [a+b ≤ 1] (definition of μ), i.e. Σ_x m(x) t^x = 1+x+y. To turn it
into an equation for N one needs m(x) as a function of ν on the blocks; item 2 of the summary shows that no such
function exists, already for two-block x of size 7. In the one-colour case the system does close for a trivial reason:
ν(n,0) = PL(n,0) (PLog(1+x) = x − x^2), because all pure blocks of size ≥ 3 have ν = 0 (ANS-120 support theorem).
Precise obstruction: [0̂,x] is the *image* of ∏_i [0̂,u_i] under multiset union, not a quotient of it by a group acting
blockwise; both the extra identifications (O1) and the failure of quotient = orbit space (O2) change μ.

## 3. Size of the corrections (numbers, `pe.py`, `defect.py`, `plog.py`)
Defect against the PE model, D(x) = Π_u mc(ν(u),k_u) − m(x). Atoms do not change D ([0̂, x+{e}] ≅ [0̂,x] for an atom
e, PROVED: the e-block of any Q ≤ x+e is forced). Over x ∈ V(a,b) without atoms, ≥ 2 blocks:

| (a,b) | ν | Σ D | Σ|D| | #{D≠0} | Σ|m| |
|---|---|---|---|---|---|
| (7,2) | 7 | 2 | 4 | 3 | 13 |
| (5,5) | −18 | 9 | 11 | 7 | 74 |
| (6,6) | −4 | 62 | 132 | 31 | 258 |
| (7,7) | 344 | 411 | 1391 | 106 | 1292 |
| (13,2) | 33 | 12 | 40 | 9 | 71 |
| (12,3) | 125 | 33 | 279 | 32 | 479 |
| (9,6) | −374 | −490 | 1992 | 157 | 1964 |
| (8,7) | −1018 | −917 | 3907 | 180 | 3460 |

[x^a y^b] PE[N] (= total defect including atom-padded x): (6,6) 33, (7,7) 212, (8,7) −470, (13,2) 8, (12,3) 18.
Two-block defects with |u|+|v| ≤ 9 (m vs ν(u)ν(v) or mc): {(3,1),(2,1)} −2/−1, {(4,1),(2,1)} 2/1, {(3,1),(3,1)} 1/0,
{(3,2),(2,1)} 3/2, {(5,1),(2,1)} −2/−1, {(4,1),(3,1)} −3/−1, {(4,2),(2,1)} −5/−3, {(3,2),(3,1)} −4/−2,
{(3,2),(2,2)} −1/−2. All involve a block (r,1) or (r,2) with r ≥ 2 together with a smaller block of the same "shape";
|m| is often *larger* than |ν(u)ν(v)|, so the corrections do not have a sign or a size advantage.
Against the orbit model: ν − PL at (7,7) is 344 − (−245) = 589, at (8,7) −1018 − 429 = −1447; on rows
PL(a,2) ≈ a/2 while ν(a,2) is Fibonacci, so ν − PL ≈ ν. The diagonal growth of PL is 4 per step of a (C(2a,a)/2a),
larger than ν's ≈ 2.8, so on the diagonal the correction must cancel the main term.
Conclusion: neither model is a perturbation of the truth in the computed range.

## 4. Equivalence (PROVED)
If N has exponentially bounded coefficients, PE[N] is analytic on a small polydisk, so D is exponentially bounded.
Conversely if D is, F = 1+x+y+D is analytic near 0 with F(0)=1, so log F(t^k) = O(|t|^k) uniformly on a small
polydisk and PLog F = Σ_k μ(k)/k log F(t^k) converges there; Cauchy's estimate bounds ν. Same with PL in place of PE
(PL is bounded by 2^{a+b}).

## Not done
- No recursion expressing m(u,v) through smaller data; the ANS-120 core recurrence was not re-derived in this frame.
- r(c) statistics (how many chains have r ≥ 2, and the signed sum) were not tabulated; that is the natural next
  object: the target is equivalent to an exponential bound on Σ_c (−1)^{dim c}(r(c) − 1).

Files: `mtab.py` (m for all x, a+b ≤ 15, `mtab15.pkl`), `two.py`, `plog.py`, `orbit.py`, `sym.py`, `pe.py`, `defect.py`.
