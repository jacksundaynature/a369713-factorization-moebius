ANS-154 — b = 3: progress on Lemmas 1–3 of ANS-150 §B

Started 2026-12-12 12:25 JST. This file continues ANS-150, which is frozen at
sha256 ba40cff1c14ad355221dfef8b59e3debfd8a2b1515c7a229ba4ccb9e33e11696.
No Lean. The programs of §§1–4 are published in `compute/b3_lemma1/`.
Notation as in ANS-150. All lower intervals are taken in S, where L_S ≃ L_V (ANS-150 §B.1 Step 5).

## 1. The model of L(p,q,r) (PROVED; machine-checked against S for a ≤ 7)
Fix t = (p,q,r) with p ≤ q ≤ r, a = p+q+r, and at most one part equal to 1. An element of S_{a,3} below
z_t = {(p,1),(q,1),(r,1)} has three blue blocks, with red counts u = (u1 ≤ u2 ≤ u3), plus a flag f (one (2,0) block
or none), and red singletons.

Order: (u,f) ≤ (u',g) iff some bijection σ of the blocks has u_i ≤ u'_{σ(i)} for all i, and, if f = 1 and g = 0,
some block gains ≥ 2 under that σ. The proof is that of ANS-150 A.2. The (2,0) can only stay a (2,0) or enter a blue
block, and the totals match automatically.

Two consequences:
- For flagless elements, u ≤ u' iff the sorted vectors satisfy u_i ≤ u'_i (sorted domination).
- As in ANS-150 A.2, deleting surplus red singletons identifies the interval below (u,0) with L(u) for every a.
Code: `model3.py`.

## 2. The flag lemma for L(t) (PROVED)
Let h(u,0) = (u,1) when u_1+u_2+u_3+2 ≤ a. Let W = flagless x ∈ L(t) such that h(x) is undefined or ∉ L(t).
Exactly as in ANS-150 A.3:
- W is an upper set of L(t);
- h is a closure operator on L(t) ∖ W, whose image is the flagged part, with minimum e = {(2,0)};
- e ∈ L(t) whenever r ≥ 2.
So **L(t) ∖ W is contractible.**

## 3. The generic suspension step (PROVED)

**Theorem 3.1.** If r ≥ q+2, then L(p,q,r) ≃ Σ L(p,q,r−1).

Notation:
- W2(p,q) is the set W of ANS-150 A.3(c) for the pair (p,q) (the b = 2 set), and Ŵ2 = W2(p,q) ∪ {(p,q)}.
- c = (p,q,r−1).
- A(t) = L(t) ∖ {c}.
- N(t) = L(t) ∖ {w ∈ W : w has a deficit representation with first deficit 0}, where w = t − d (after sorting)
  with d ∈ {0,1}^3.

**Lemma 3.2 (shape of W when r ≥ q+2).**
  W = { (s, r−e) : s ∈ Ŵ2, e ∈ {0,1} } ∖ {top}.
For w, w' ∈ W: (s,r−e) ≤ (s',r−e') iff s ≤ s' in the b = 2 order and e ≥ e'.

*Proof.* Let x = (x1,x2,x3) be flagless with x ≤ t.
- If x3 ≤ r−2, the identity matching gives the third block a gain ≥ 2, so x ∉ W. Hence x3 ∈ {r−1, r}.
- x3 ≥ r−1 ≥ q+1, so in every matching x3 goes to the r-slot.
- The remaining condition on (x1,x2) against (p,q) is exactly the b = 2 condition of A.3(c): no matching, identity
  or swap, gives a gain ≥ 2.
- Comparisons between elements of W must also send third part to third part, for the same reason (both third parts
  are ≥ q+1).
Note that r ≥ 2, so a part r or r−1 never equals 1 unless r−1 = 1, i.e. t = (0,0,2), which is consistent. ∎

**Step A: A(t) ≃ K(t) := (L ∖ W) ∪ U, where U = {(s,r) : s ∈ W2}.** In A(t), remove the elements (s, r−1),
s ∈ W2, in order of increasing deficit of s. By 3.2, the up-set of (s,r−1) in what remains is {(s',r) : s' ≥ s}.
- When s has deficit 1, this set is {(s,r)}: the element ((p,q),r) is the top, and ((p,q),r−1) = c has been
  removed.
- Afterwards, the (s',r−1) with s' > s are already gone, so the set has the minimum (s,r).
So each removal is (F2). These are all the elements of W with e = 1 other than c.

**Step B: K(t) is contractible.** By induction on a, assume A(t') and N(t') are contractible for all t' with
r' ≥ q'+2 and a' < a. U is an upper set of K, and K ∖ U = L ∖ W is contractible. The cases follow ANS-150 A.3(c),
(d) for (p,q).
- **p = 0.** U = {u = (0,q−1,r)} (empty if q = 0). W ∩ L(u) = {(0,q−1,r−1)} = c(u). By (F1), K ≃ Σ A(u), which is
  contractible.
- **q = p+1, p ≥ 1.** U = {(p,p,r), (p−1,p+1,r)}, without (p,p,r) when p = 1. This is an antichain of maximal
  elements. For each u in it, W ∩ L(u) = {c(u)}. Here (p−1,p,·) ∉ W, by the swap with gain 2. So
  K ≃ ⋁ Σ A(u), which is contractible.
- **q = p ≥ 1.** U = {u1 = (p−1,p,r), u3 = (p−1,p−1,r)}, without u3 when p = 2. Then:
  - In K, u3 has up-set {u1}, so (F2) gives K ≃ (L ∖ W) ∪ {u1}, which is ≃ Σ (L(u1) ∖ W) by (F1).
  - W ∩ L(u1) = {c(u1), u3, (p−1,p−1,r−1)}. Relative to u1 these have deficits (0,0,1), (0,1,0), (0,1,1), all with
    first deficit 0.
  - So L(u1) ∖ W = N(u1), which is contractible.
- **q ≥ p+2, p ≥ 1.** U = {u1 = (p,q−1,r), u2 = (p−1,q,r), u3 = (p−1,q−1,r)}, with u3 < u1, u2.
  - In K ∖ {u1}, u3 has up-set {u2}. Then (F2) and (F1) give K ∖ {u1} ≃ Σ (L(u2) ∖ W).
  - W ∩ L(u2) = {(p−1,q,r−1), u3, (p−1,q−1,r−1)}, which relative to u2 have deficits (0,0,1), (0,1,0), (0,1,1). So
    L(u2) ∖ W = N(u2), which is contractible.
  - Then K = (K ∖ {u1}) ∪ {u1} with u1 maximal, so K ≃ Σ Δ(K_{<u1}), where K_{<u1} = L(u1) ∖ {c(u1), (p−1,q−1,r−1)}.
  - In A(u1) = L(u1) ∖ {c(u1)}, the element (p−1,q−1,r−1) has up-set {u3}: in L(u1) it lies below only c(u1)
    and u3. So by (F2), K_{<u1} = A(u1) ∖ {(p−1,q−1,r−1)} ≃ A(u1), which is contractible.

**Step C: N(t) is contractible (r ≥ q+2).** N(t) = (L ∖ W) ∪ {w ∈ W : every representation has first deficit 1}.
- **p = 0.** The kept set is empty, so N = L ∖ W.
- **q ≥ p+2.** The kept elements are (p−1, q−d2, r−d3), d2, d3 ∈ {0,1}.
  - Remove (p−1,q,r−1): its up-set is {(p−1,q,r)}.
  - Remove (p−1,q−1,r−1): its up-set {(p−1,q−1,r), (p−1,q,r)} has the minimum (p−1,q−1,r).
  - Remove (p−1,q−1,r): its up-set is {(p−1,q,r)}.
  - What is left is (L ∖ W) ∪ {(p−1,q,r)} ≃ Σ (L(p−1,q,r) ∖ W). The elements of W below (p−1,q,r) have, relative to
    it, deficits (0,1,0), (0,0,1), (0,1,1), so this is Σ N(p−1,q,r).
- **q = p+1.** (p,p,·) = t − (0,1,·) has a representation with first deficit 0, so it is removed. (It also has the swapped representation with deficits (1,0,·), which does not matter.)
  - The kept elements are (p−1,p+1,r) and (p−1,p+1,r−1).
  - The second is a beat point under the first.
  - So N ≃ Σ (L(p−1,p+1,r) ∖ {its c}) = Σ A(p−1,p+1,r).
- **q = p ≥ 1.** (p−1,p,·) has a representation with first deficit 0, so it is removed.
  - The kept elements are (p−1,p−1,r) and (p−1,p−1,r−1), except when p = 2, where they are excluded as (1,1,·).
  - In the same way, N ≃ Σ A(p−1,p−1,r) (or N = L ∖ W when p = 2).

All references are to triples with smaller a that still satisfy r' ≥ q'+2. Base: a small, or p = 0 for N. This closes
the induction. A(t) contractible together with (F1) for the maximal element c, where L_{<c} = L(p,q,r−1), gives
Theorem 3.1. ∎

Machine checks (`l3K.py`, `l3M.py`, all triples with a ≤ 10 or a ≤ 9):
- A(t) and K(t) are acyclic, and W has the product form of 3.2.
- M(t,{2,3}) = N(t) is acyclic whenever r ≥ q+2.

**Corollary 3.3.** Lemma 1 (ANS-150 §B.1) reduces to the two boundary families L(p,q,q) and L(p,q,q+1) with
1 ≤ p ≤ q. The case p = 0 is Theorem A, via L(0,q,r) ≅ L(q,r).

## 4. Lemma 1 for all a (PROVED, computer-assisted; the extension to all a is argued in 4.3)

**Theorem 4.1.** For every t = (p,q,r) (at most one part equal to 1), H̃(L(t)) is free and concentrated in degree
a−2. This is Lemma 1 of ANS-150 §B.1.

### 4.1 The rules
For D ⊆ W(t), let P(t,D) = L(t) ∖ D, and call it TC if H̃(P(t,D)) is concentrated in degree a−2. The program
`l3tc.py` decides TC(t,D) by the following rules. Each rule is a standard fact.
- (flag) P ∖ (W ∖ D) = L ∖ W is contractible (§2; needs r ≥ 2).
- (beat) An element w ∈ Q = W ∖ D whose up-set in P is non-empty with a minimum can be deleted (F2). Since W is an
  upper set of L, up-sets of elements of Q lie in Q, so this is a check inside Q.
- (empty) If Q becomes empty, P ≃ L ∖ W is contractible: TC with rank 0.
- (cone) Let c be maximal in the reduced P. Then P = P' ∪ (c * link), with P' = P(t, D ∪ beats ∪ {c}) and
  link = L(c) ∖ (removed elements below c) = P(c, D_c). Here D_c ⊆ W(t) ∩ L(c) ⊆ W(c), so the recursion stays in the
  family, using the independence of a from §1. The long exact sequence of the pair gives:
  - if rk c = a−1 and both P' and the link are TC, then P is TC, and rank P = rank P' + rank link;
  - if the link is acyclic and P' is TC, then P is TC, and rank P = rank P'.

These rules prove TC by induction on a, then on |W ∖ D|. Freeness holds because degree a−2 is the top dimension.

### 4.2 Machine run
`l3tc_run.py 120`: every triple with 3 ≤ a ≤ 120 is TC(t,∅), with no failures (18 s; no homology computation
anywhere). The ranks agree with the integral homology computed directly for a ≤ 9, e.g. β(L(2,3,4)) = 8 and
β(L(3,3,3)) = 1. For p = 0 they agree with Theorem A (F_q or F_{q−2}) for all r ≤ 15. So **Lemma 1 is PROVED for all
a ≤ 120**: the rules are sound, and the run is a complete certificate.

### 4.3 All a — computer-assisted proof (prover + all-D base check); refereed in ANS-156; the repaired induction cross-checked by author and referee

The first version of this subsection had real gaps, which the referee report ANS-156 (iii) pointed out:
- its base checked only the pairs (t,D) that the run happened to reach, while the induction uses children of larger t;
- the representative t0 must have a0 ≥ 17;
- the type lemma was only sketched.
The repair below is the referee's (ANS-156 (iii)). I have re-checked it as its referee, re-run its finite base with
my own code, and give it here in my own words.

**Notation.** κ_m(t) = (min(p,m), min(q−p,m), min(r−q,m)). For d ∈ {0,1}^3 put x_d = sort(t−d). The pattern of
D ⊆ W(t) is the set {{d : x_d = x} : x ∈ D}. status(t,D) ∈ {fail, 0, +} is the outcome of `l3tc.tc(t,D)`: no
certificate, TC with rank 0, or TC with positive rank.

**Type lemma.** Suppose κ4(t) = κ4(t'). Under d ↦ d, the following data agree for t and t':
- validity of x_d, and which entries equal 0 or 1;
- the equalities x_d = x_e;
- every comparison (x_d,f) ≤ (x_e,g), including e = 0, i.e. the top;
- W-membership;
- the rank a − |d|;
- the prover's tie order (rank, then lexicographic order of x_d);
- for c = x_d, the pattern of each x_e < c relative to c;
- κ3(x_d).

*Proof.*
1. **Comparisons.** A comparison asks for a permutation π with t_i − t_{π(i)} ≤ d_i − e_{π(i)} ∈ {−1,0,1}. In the
   flagged-below-flagless case it also asks for a gain t_{π(i)} − t_i − (e_{π(i)} − d_i) ≥ 2 at some i, i.e.
   t_{π(i)} − t_i ≥ 1, 2 or 3. The differences t_i − t_j are 0, ±g1, ±g2, ±(g1+g2), and they are compared only with
   numbers of absolute value ≤ 3. So gaps capped at 3 decide them.
2. **Validity.** Validity and the tests "entry = 0 or 1" ask whether t_i ∈ {d_i, d_i+1}. That is decided by
   min(p,3) and the capped gaps (q ≤ 2 forces p and g1 small, and so on).
3. **Sorting, equality, tie order.** These are comparisons of the same kind.
4. **Children.** κ3(x_d) involves the parts of t−d after sorting: p−δ and gaps g ± 1. Capping those at 3 needs t's
   values capped at 4. ∎

**The run is determined by local data.** I checked against the code that `tc(t,D)` depends only on the items of the
type lemma, on statuses of (t,D') with D' ⊋ D (same t), and on statuses of children (x_d, D_c):
- the beat loop reads only order relations inside W(t);
- the cone loop reads the order, the tie order, whether rk c = a−1 (i.e. |d| = 1), and the two child statuses;
- the returned class depends only on the classes of P' and of the link: "+" iff one of them is "+" in the coatom
  case, and the class of P' in the acyclic-link case;
- the branch for tiny t (t[2] < 2) is never reached when a ≥ 11.

**Induction.** Let P(a) be the statement: for every valid t of size a and every D ⊆ W(t),
status(t,D) = Φ(κ3(t), pattern D) for a fixed function Φ.
- **Base, 14 ≤ a ≤ 32: finite check over ALL D ⊆ W(t), not only reached pairs.**
  - Referee's run: 76146 pairs, 1794 classes, 0 inconsistencies.
  - My independent re-run (`l3allD.py`, my own enumeration and keying, 2026-12-12): 76146 pairs, 1794 classes,
    0 inconsistencies, 0 failures at D = ∅.
  This also fixes Φ.
- **Step, a ≥ 33.**
  1. Some coordinate of κ4(t) is capped: if all three were exact, a ≤ 3·3 + 2·3 + 3 = 18.
  2. Pick t0 with κ4(t0) = κ4(t) and 17 ≤ a0 ≤ 32. Raising a capped coordinate p, g1 or g2 changes a by 3, 2 or 1,
     and the minimal member of the class has size ≤ 24, so this is possible.
  3. Compare the runs on (t,D) and (t0,D) by an inner induction on |W ∖ D|:
     - the local data coincide (type lemma);
     - the same-t calls (t,D') have larger D' and coincide by the inner hypothesis;
     - each child c = x_d of t corresponds to the child c0 of t0, with κ3(c) = κ3(c0) and equal patterns.
     The children of t have sizes a−1 … a−3 ≥ 30, so P applies. The children of t0 have sizes ≥ 14, so the base
     applies. Hence the children have equal statuses.
  4. So status(t,D) = status(t0,D) = Φ(κ3(t), pattern D).
- **Conclusion.** Φ(κ, ∅) ≠ fail for every class (base check), so TC(t,∅) holds for all t with a ≥ 14. For a ≤ 120
  it is also the direct run of §4.2.

**Verdict: Lemma 1 (Theorem 4.1) is PROVED for all a, computer-assisted.**
- The finite input is the 14 ≤ a ≤ 32 all-D check, run by two independent programs, plus the direct runs.
- The prover's rules and the type lemma are proved by hand.
- The 176-class statistic of the first version is neither needed nor sufficient, and is withdrawn.

## 5. Lemma 2 (L(y_l), y_l = {(a−l,2),(l,1)}): the same prover, partial

- **Model.** `model2y.py` handles intervals below y = J(k,l) (k = a−l). It has two kinds of elements: J(k',l',f), with
  a 2-blue block (k',2) and a block (l',1); and D(u,f), with three single-blue blocks. Its order is checked against
  S_{a,3} for a ≤ 7.
- **Prover.** `l2tc.py` uses the same sound rules as §4.1, with base cases (|L| ≤ 12, or no room for a flag) decided
  by direct integral homology.
- **Results.**
  - All y_l are certified for a ≤ 7.
  - For 8 ≤ a ≤ 11, every y_l is certified except (k,l) ∈ {(6,2), (7,2), (6,3), (8,2), (7,3), (6,4), (9,2), (8,3),
    (7,4), (6,5)}.
  - For a ≤ 22 overall: 153 certified, 120 not.
  - The certified ranks agree with the direct homology (ANS-150 §B.3), e.g. a = 9: 12, 9, –, –, 12, 7, 4, 1, 1, 1.
- **Why it stops (an exact obstruction, not a bug).** For y = J(6,2) at a = 8, W has:
  - 6 coatoms: J(5,2), D(2,3,3), D(0,2,6), D(1,2,5), D(2,2,4), J(6,1);
  - 6 elements of rank a−2, each below 2–4 of the coatoms.
  Every removal order eventually needs the link of a D-coatom with two of its own coatoms removed. Examples:
  - L(2,3,3) ∖ {(2,2,3), (1,3,3)} has H̃_5 = Z, one below its top degree 6;
  - L(0,2,6) ∖ {(0,1,6), (0,2,5)} has H̃_5 = Z.
  So the top-concentrated framework cannot close there. Closing it needs the actual connecting maps (surjectivity of
  H̃(L(c)) → ⊕ H̃(L(c'))), which is the same kind of statement as Lemma 3.
- **Status.** Lemma 2 is PROVED for the certified instances listed above (computer, sound rules). It is NOT PROVED in
  general.

## 6. Status (12:45 JST)
- Lemma 1: PROVED for all a, computer-assisted (§4.3, repaired after ANS-156).
- The homotopy step L(p,q,r) ≃ ΣL(p,q,r−1) for r ≥ q+2: PROVED by hand (§3).
- Lemma 2: partial (§5).
- Lemma 3: no progress beyond ANS-150 §B. Lemmas 2 and 3 now share a single obstruction: surjectivity of maps
  between the top homologies of lower intervals. A global argument (e.g. an explicit basis of top homology,
  "Fibonacci-type" generators as in Theorem A, on which these maps are visibly onto) looks like the right next step.

---

*Editorial note (added on publication; not part of the report; lines 1–233 unchanged except line 5, which was neutralized: a working folder).* Source version sha256 479179fa616535747a6a4106ed851e980d9e8347553361104c3adef1751c5433. This frozen version was refereed twice, by two independent models. (1) A separate Claude instance (ANS-156 Parts 3–4): §3 ACCEPT; §4.1–4.2 ACCEPT; §4.3 ACCEPT. The first version of §4.3 was MAJOR, and the repaired induction printed here was written by that referee and checked by the author. (2) OpenAI Codex (ANS-160): §3 MINOR; model and prover ACCEPT; induction ACCEPT; independent recomputation ACCEPT. Status of Lemma 1: computer-assisted proof; refereed internally by two independent models; not peer-reviewed. Corrections to §3 from ANS-160 (the report is frozen and not edited; Theorem 3.1 and Lemma 1 are unaffected): (a) lines 35 and 42: for (p,q) = (0,1) the open interval is empty, so W2(0,1) = ∅, but the product formula needs the convention Ŵ2(0,1) = {(0,0),(0,1)} (e.g. W(0,1,3) = {(0,0,2),(0,0,3),(0,1,2)}); the p = 0 case of Step B already uses this convention; (b) line 90: delete the parenthesis "(It also has the swapped representation with deficits (1,0,·), which does not matter.)", which is false: those deficits give (p−1,p+1), not (p,p); (c) lines 69–73: at p = q = 2 the elements u3 and (p−1,p−1,r−1) are invalid and are omitted, and the beat deletion is skipped; the link is still N(u1). Lemma 1 is computed for a ≥ 3; a = 1, 2 are immediate (L(0,0,1) = ∅, L(0,0,2) ≃ S^0, L_V(0,1,1) contractible). What must be trusted is listed in `proofs/results_2026-12-12e.md` §1.3. §5 (Lemma 2, partial) is computer-assisted and unrefereed; its programs (`l2tc.py`, `model2y.py`) are not part of this repository, and Lemma 2 is NOT PROVED in general. Lemma 3 is NOT PROVED. The program files named in §§1–4 are in `compute/b3_lemma1/`; the other file names (`l3K.py`, `l3M.py`) are not part of this repository. No human has checked this report. Later (2026-12-12): Lemma 1 is also proved by hand (ANS-161, by OpenAI Codex, refereed in ANS-163; `proofs/results_2026-12-12f.md`). That proof uses §3 (Theorem 3.1) of this report, but not §4.
