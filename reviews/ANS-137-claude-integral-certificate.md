ANS-137 — Integral homology and checkable certificates for V_bar_{4,4} and V_bar_{5,4}

Written 2026-12-11 (JST from `date`; work 21:15-21:53). Folder: working folder (published files listed below).
No Lean, no git, no outward writes; `nice -n 15`, one run at a time; largest run 11 s and 1.07 GB.

## Claims
Let V(a,b) be the poset of partitions of the multiset {1^a,2^b} (= Pi_{a+b}/(S_a x S_b), multisets of nonzero vectors
of N^2 summing to (a,b), ordered by merging), and V_bar its proper part (open interval (0hat,1hat)), d = a+b-3.

1. **(4,4)** (d = 5). H~_*(Δ(V_bar_{4,4}); Z): H~_4 = Z/2, H~_5 = Z^8, all others 0.
   Hence Δ(V_bar_{4,4}) is **not homotopy equivalent to any wedge of spheres** (its integral homology has torsion).
2. **(5,4)** (d = 6). H~_*(Δ(V_bar_{5,4}); Z): H~_5 = Z, H~_6 = Z^14, all others 0, no torsion.
   Hence Δ(V_bar_{5,4}) is **not homotopy equivalent to a wedge of spheres of top dimension** (H~_5(Q) != 0).
   It is consistent with a wedge S^5 ∨ (S^6)^{∨14}; that was not tested.
Both computations are on V_bar itself (not on the support subposet S), so they do not depend on the equivalence
Δ(S_bar) ≃ Δ(V_bar) of ANS-133. Both pairs answer Question 1.1 of Babson–Hersh (arXiv:math/0311265) in the negative
for these multisets, as worded in the paper (I did not re-read the paper myself). I did no literature search of my own and
claim no novelty.

## Files (published: the script in `compute/`, the two certificates in `data/`)
- `multiset_partition_homology.py` (226 lines, standard library only, English comments, no project names): builds
  V(a,b), the order complex of its proper part, computes reduced integral homology in every degree (unit-pivot
  elimination over Z, which is unimodular, then the Smith form of the remaining dense block), and checks certificates.
  Usage: `python3 multiset_partition_homology.py a b [certificate.json] [--no-homology]`.
- `cert_4_4_torsion.json` (707 kB), `cert_5_4_rational.json` (458 kB): certificates (simplices written as lists of
  elements, each element a list of vectors).
- Finders (not needed for checking): `find_torsion.py` (GF(2) bitset elimination), `find_rational.py` (exact
  Fraction elimination), `sub_hom.py` (homology of lower intervals), `sizes.py`.
- SHA-256 (`shasum -a 256`):
  script bd9b83903488be5af12e54a43381f00266534cb366feadd0c93a96300a7d0fb9,
  cert_4_4 f5c7f123fefcabfff4e2c8b21ac3333bcbd903623b4fa62ce3574019ea8d124f,
  cert_5_4 b9ca35cb79f34a699bf482616a4d200268d843f73aebe6322debcd046b814b50.
- The script is 226 lines (over the 200-line target by the certificate checker and the dense Smith step).

## Output (full runs)
| (a,b) | simplices (f-vector) | H~ (Z) | time |
|---|---|---|---|
| (2,2) | 14 [7,7] | H1 = Z | <0.1 s |
| (3,2) | 77 | H2 = Z^2 | <0.1 s |
| (3,3) | 594 [29,154,267,144] | H3 = Z^3 | <0.1 s |
| (4,3) | 4,830 | H4 = Z^5 | <0.1 s |
| (5,2) | 3,215 | H4 = Z^4 | <0.1 s |
| (5,3) | 42,007 | H5 = Z^8 | 0.4 s |
| (4,4) | 50,223 [107,1593,8015,17426,16986,6096] | H4 = Z/2, H5 = Z^8 | 0.5 s |
| (5,4) | 537,926 [187,4420,33849,114146,188765,150390,46169] | H5 = Z, H6 = Z^14 | 11 s, 1.07 GB |
The small cases agree with |nu| (b <= 3: homology concentrated in degree d with rank |nu(a,b)|) and with the mod-p
tables of ANS-127.

## Certificates and what the checker verifies (independent of the homology routine)
**(4,4), 2-torsion in degree 4.** Data: an integral 4-chain z (2,544 simplices), an integral 5-chain w (848 simplices,
coefficients 1), and a mod-2 cochain phi (28 simplices, value 1). The checker verifies exactly:
(i) ∂z = 0 over Z; (ii) ∂w = 2z over Z; (iii) phi(∂c) ≡ 0 mod 2 for every 5-simplex c of Δ(V_bar_{4,4}) (phi is a
mod-2 cocycle); (iv) phi(z) ≡ 1 mod 2.
Proof that this suffices: if z = ∂u over Z then phi(z) = (δphi)(u) ≡ 0 mod 2, contradicting (iv). So [z] != 0 in
H~_4(Z), and 2[z] = 0 by (ii). An element of order exactly 2 exists, so H~_4(Z) has torsion; a wedge of spheres has
free homology.
**(5,4), rational class in degree 5.** Data: an integral 5-cycle z (1,536 simplices) and an integral 5-cochain phi
(91 simplices). The checker verifies exactly: ∂z = 0; phi(∂c) = 0 over Z for every 6-simplex c; phi(z) = 2.
Proof: if k z = ∂u for some k >= 1, then 2k = phi(kz) = (δphi)(u) = 0, impossible. So [z] has infinite order and
H~_5(Q) != 0, while a wedge of 6-spheres has H~_5 = 0.
Check runs: `python3 multiset_partition_homology.py 4 4 cert_4_4_torsion.json` (0.5 s, "certificate in degree 4
verified (modulus 2, pairing 1, witness multiple 2)"); `... 5 4 cert_5_4_rational.json` (11 s, "certificate in
degree 5 verified (modulus 0, pairing 2)").

## Where the classes come from (description of the certificates)
Both classes come from a single coatom x whose lower interval (0hat,x) has homology one degree below its top; removing
x (a maximal element of V_bar) gives the long exact sequence that lifts that class one degree up, to degree d-1.
- (4,4): x0 = {(2,2),(2,2)} (two equal blocks). Integrally H~((0hat,x0)) = H~_3 = Z/2 and nothing else (`sub_hom.py`)
  — the homology of a Moore space M(Z/2,3); top dimension of (0hat,x0) is 4. The swap of the two equal blocks is the
  source of the Z/2. The mod-2 cocycle phi lives in a small neighbourhood of x0: its 28 simplices use only the blocks
  (2,0),(1,1),(2,1),(1,2),(2,2),(2,3),(4,3) (non-singleton parts listed per element in the finder output), and x0 itself
  occurs in it. I did not find a smaller cycle representative; the RP^2-like piece is visible only through the
  homology of (0hat,x0), not as an explicit small subcomplex.
- (5,4): x = {(3,2),(2,2)} (distinct blocks, the second fits in the first). Integrally H~((0hat,x)) = Z (degree 4)
  ⊕ Z^2 (degree 5 = top). The cycle is z = (K * x) + W, where K is the fundamental cycle (152 simplices, coefficients
  ±1) of the 22-element 4-pseudomanifold of ANS-133 §C, x is appended as the top element of each simplex, and W
  (1,384 simplices, integral) satisfies ∂W = K inside V_bar minus all coatoms. The cocycle is phi(c ∪ {x}) = psi(c),
  zero elsewhere, where psi is an integral 4-cocycle of (0hat,x) with psi(K) = 2; phi is a cocycle because x is
  maximal in V_bar, so δphi on a 6-simplex through x is δpsi on its lower 5-face.

## Not done / caveats
- The homology routine itself is a standard exact algorithm but is not separately certified; the two certificates
  prove the two essential facts (torsion at (4,4), rational class below the top at (5,4)) without it. The vanishing of
  the other degrees and the exact ranks 8 and 14 rest on the routine (and agree with the independent mod-p tables of
  ANS-127).
- No smaller support for the torsion cycle; no identification of a subcomplex homeomorphic to RP^2 or a Moore space.
- Babson–Hersh's second question (the puzzle of their §5.8) was not considered.

---

*Editorial note (added on publication; not part of the report, lines 1–87 unchanged).* **Correction on priority (2026-12-12).** The two statements of this report (an element of order 2 in H~_4 for (4,4); a rational class in H~_5 for (5,4)) are Theorem 1(a),(b) of A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811), proved there with integral certificates; the statement in line 16 that both pairs answer Question 1.1 in the negative is that earlier result. The certificates of this report are later, independently made confirmations, not new results. See ANS-143 (not refereed) and `proofs/results_2026-12-12a.md`.
