# ANS-145 (Claude): Krstic's 254-shape data compared with our results

Written 2026-12-12 00:40 JST (from `date`).

**Inputs.**
- The Zenodo bundle (zip, 191 KB) was fetched with a web-fetch tool.
- Only data and text files were extracted into a separate folder: betti.json, README.txt,
  snf_4_4_and_4_2_2.log, multiset_partitions.tex. No code from the bundle was run.

**My own scripts:**
- compare.py, output in compare_out.txt (not included in this repository).
- torsion.py, output in torsion_out.txt (not included in this repository).

**Reading of betti.json.** Betti numbers are listed for dimensions −1..n−3, at the primes 2, 3, 5, 7, 10^9+7 and 2^31−1. I use p = 2^31−1
as the rational proxy. It is an upper bound for the rational Betti numbers, and Krstic says the same (Krstic §4, "Scope and inference").

## 1. Coverage and agreement with our tables

**Coverage.** The README lists the 254 shapes. They are:
- all partitions of n ≤ 10;
- all (a,b) with a+b ≤ 15, and those inside (8,8), (10,6), (13,6), (16,4);
- every shape inside 16 larger shapes with 3–6 parts.

By number of parts: 19 / 78 / 62 / 45 / 22 / 14 / 7 shapes with 1 to 7 parts. The largest n is 20.

**Agreement: all 41 two-colour shapes we have agree, with 0 disagreements.** Sources on our side: `data/nu_homology_table.csv` for 34 shapes
and `data/nu_betti_table.csv` for 7 more. Compared: rational/large-prime Betti numbers, mod-2 Betti numbers, and ν = μ.
- The disputed points of the ANS-127 addendum are all confirmed by Krstic's independent program:
  - (6,6) 71/75, mod 2 74/78;
  - (7,5) 40/71;
  - (8,4) 4/64, mod 2 6/66;
  - (9,4) 10/101.
- Our β_{d−1} values obtained from χ are exactly Krstic's computed values: (8,5) 72, (7,6) 189, (10,4) 22 (mod 2: 24).
  - These rested on the assumption "nothing below d−1". In these three shapes that assumption is true.
- Caveat: Krstic's own naive cross-check covers only 77 shapes, roughly n ≤ 9 plus (6,4), (5,5), (4,4,2), (4,3,3). Beyond those, the
  numbers rest on the resolution program alone (Krstic §4, "Validation"). The agreement with our independent hm, topk, top1 and top2
  codes therefore also validates their program on the 2-colour shapes up to (10,4), (7,6), (8,5).

## 2. Our conjecture "H̃(V̄) only in degrees d, d−1" is refuted by Krstic's data

**Status.** NUMERICAL, from Krstic's resolution program. Not certified, and not reproduced by us (V_{8,6} was beyond the resources
used here).

**Two colours.**
- Minimal shape: **(8,6), n = 14, d = 11.**
  - At p = 2^31−1: H9 = 1, H10 = 400, H11 = 226.
  - H9 = 1 at all five odd primes, and H9 = 4 at p = 2.
  - Consistency: μ = −1 + 400 − 226 = 173, which equals Krstic Table 1.
- Minimality: all (a,b) with a+b ≤ 13 are covered and are top two. At n = 14, (7,7), (9,5) and (10,4) are top two; only (8,6) is not.
- Further two-colour shapes with homology at d−2 (large prime):

  | shape | H_{d−2} |
  |---|---|
  | (8,7) | 8 |
  | (9,6) | 12 |
  | (8,8) | 43 |
  | (10,6) | 47 |
  | (11,6) | 164 |
  | (12,6) | 419 |
  | (13,6) | 1054 |

  - Every computed shape with b = 6 and a ≥ 8 is in this list, as are (8,7) and (8,8).
  - (10,5), (11,5), (12,5), (13,5) are top two.
- At (8,8) the mod-2 data imply 2-torsion in H̃_10, which is d−3.

**Three or more colours.**
- **Integrally, the minimum is n = 10.** (4,4,2), (4,2,2,2) and (2,2,2,2,2) have 2-torsion in H̃_{d−2} = H̃_5, with ranks 2, 6 and 24.
  - The integral computation in Krstic §4 confirms (Z/2)^2 in H̃_4 for (4,2,2), not for (4,4,2). So for (4,4,2) the torsion position is
    inferred from field data.
- **Rationally, the minimum is n = 11**, since all n ≤ 10 are covered and have none.
  - (4,4,3): H6 = 1, H7 = 12, H8 = 1058.
  - (5,4,2): H6 = 6, H7 = 18, H8 = 637.
- Lower degrees still: (5,4,4) has H7 = 6 at d−3, with d = 10. (4,4,4,2) has 2-torsion at d−4.
- In total, 45 of the 254 shapes have homology at ≤ d−2 at some prime.

**Torsion positions and orders (inferred from mod p versus 2^31−1; Krstic notes that orders are not determined).**
- Torsion is not always in H_{d−1}. It also occurs at d−2: (8,6), (8,7), (9,6), (10,6), (11,6), (12,6), (13,6), and the 3-part shapes
  above. It occurs at d−3: (8,8), (4,4,4), (4,4,2,2), (2^6). It occurs at d−4: (4,4,4,2).
- Primes: 2-torsion and 3-torsion. 3-torsion is at d−1 for (9,6) and (6,6,3), and at d−2 for (11,6), (12,6), (13,6). None was seen at 5 or 7.
- In two colours up to n = 13, torsion appears only at d−1: (4,4), (8,4), (6,6). The (10,4) torsion (rank 2) is also at d−1.

**Consequences for us.**
- Our Conjecture G (ANS-136/139) and its specialisation "V̄_{a,b} top two" are both false. The latter is refuted at (8,6) according to
  Krstic's data.
- The ANS-139 counterexample used an upper interval of V_{10,5}. The whole V̄_{10,5} is top two in Krstic's data, so the failure is
  local there, while V̄_{8,6} fails globally.
- Any public statement that "V̄ has homology only in the top two degrees" (conjecture or numerical claim) must be corrected. It is
  correct only for the two-colour shapes with a+b ≤ 13, plus those with n ≥ 14 that Krstic lists as top two.

## 3. Krstic: conjectures, questions, methods, and overlap with our open points

**Conjecture 4.** μ_{P_(a,2)} = (−1)^{a+1} s_a, with s_{2k} = 2F_{k+1} − 1 and s_{2k+1} = F_{k+3} − 1. Verified for a ≤ 30; "We have
no proof."
- **Our repository already has this.** The b = 2 strip Σ ν(a,2) x^a = (−1+x²+x³)/((1+x)(1−x²−x⁴)) (README; ANS-120 Thm 3, refereed
  ANS-123) reproduces Krstic's formula for a = 2..30.
- PROVED (routine): both sides are rational series with denominators of degree ≤ 6 and ≤ 5. Series agreeing on more than 11 coefficients
  are identical, so Conjecture 4 follows for all a from our strip formula.
- Our README itself calls this strip "a blind re-derivation of the known p^a q² bottom formulas". So priority is not ours either; the
  source of "known" should be checked.
- Recommendation: note in the public repo that Krstic's Conjecture 4 follows from it.

**Final Question (Krstic §4).** "For which λ is Δ_λ homotopy equivalent to a wedge of spheres of dimension n−3? Is this the case for all
λ=(a,2) and (a,3)? Is there a closed formula for μ_{P_(a,b)}(0̂,1̂)?"

**Methods.**
- Minimal projective resolution over the incidence algebra, at chain level over F_p. It gives β̃ of all lower intervals [0̂,y] at
  once.
- A naive chain-complex cross-check (77 shapes).
- Smith normal form for (4,4) (all boundary matrices) and (4,2,2) (top matrix only).
- Integral certificates (cycle and cocycle) for (4,4) and (5,4).
- **No discrete Morse theory.**
- **Lean:** only (4,4). They state: "proves that there are a 4-chain z and a 5-chain w with ∂z=0 and ∂w=2z such that z is not the
  boundary of any 5-chain … not expressed through a library definition of homology."
- Also: the least N failing the Mirzavaziri–Yaqubi sign conjecture is 2^7·3^6. Their Table 1 gives μ for a+b ≤ 17: the sign fails for
  every computed b ≥ 6 and for (12,5).

**Overlap with our open points.**

| Our point | In Krstic? |
|---|---|
| V̄ concentrated in two degrees | Not stated as a conjecture. Their data refute it at (8,6) (§2). |
| Growth rates of β_d, β_{d−1} | Not discussed. Only raw tables, e.g. (7,6) (189, 132). |
| "Overtaking" (β_{d−1} > β_d) = sign flip | Sign flips are tabulated (Table 1, bold entries, a+b ≤ 17). The Betti numbers show overtaking exactly there, but Krstic does not formulate the overtaking ⇔ sign-flip link, which needs two-degree concentration and fails from (8,6). So the sign data are already there. Any public table of ν(a,b) sign flips for a+b ≤ 17 should cite Krstic Table 1 as earlier (29 Nov). |
| Δ(S̄) ≃ Δ(V̄) (ANS-133) | Not present. |
| V̄_{a,1} ≃ S^{a−2} (ANS-133 §B) | Not present as such. It follows from BH Thm 5.1 plus μ ≠ 0, which Krstic notes via Mirzavaziri–Yaqubi. |

## 4. Babson–Hersh Proposition 5.1

**BH text (arXiv v1, p.23).** "Proposition 5.1. Let λ be of hook shape. Then μ_P(0̂,1̂) = 0 if and only if λ_1 > 3(l(λ)−1) where l(λ) is
the length of λ, i.e. the number of nonempty blocks."
- Proof (p.24): "On the other hand, there are no critical cells when m = 4, k = 1 (and similarly for k = 1, m > 4)… the nonexistence of
  top dimensional critical cells for m > 3k implies the Möbius function μ_P(0̂,1̂) must be 0 for such m, k."

**Krstic (§2, "Hooks").** Mirzavaziri–Yaqubi give μ = (−1)^{n−1}(n−1)!/m! ≠ 0 for λ = (m,1^k), k ≥ 1.
- "It contradicts [BH, Proposition 5.1] … the shapes (4,1), (5,1), (6,1), (7,1,1) satisfy the inequality and have μ ≠ 0."
- "For k ≥ 1 the correct statement is that μ never vanishes; for k = 0 and n ≥ 3 it vanishes because P_(n) has a unique atom."
- They compute (4,1) by hand: μ = 1, so "Δ_(4,1) is not collapsible, whereas the proof … asserts that the discrete Morse function has no
  critical cells for m = 4, k = 1."
- Effect on BH Thm 5.1: "We have not located the source of this discrepancy and therefore cannot say whether it bears on the proof of
  [BH, Theorem 5.1]. The statement of that theorem is consistent with our computations".

**Our independent confirmation.** ANS-133 §B, refereed ACCEPT in ANS-136, proves V̄_{a,1} ≃ S^{a−2}. Hence μ(V_{a,1}) = (−1)^a ≠ 0 for
all a ≥ 2. This refutes BH Prop 5.1 for (4,1), (5,1), (6,1), … by a complete proof, not only a computation.

**Our README (line ~91).** It reads Prop 5.1 as containing μ(1^k,(k)) = 0. That is the k = 0 case (one colour), which is true. The README
should add that the "iff" is false for k ≥ 1 (Krstic; our §B).

---

*Editorial note (added on publication; not part of the report; lines 1–146 unchanged except lines 6, 7, 11, 12, 26, 27, 41, 42 and 123, which were neutralized).* This report is **not refereed**. It only reads the data and text files of the Zenodo record; no code from the record was run, and none of Krstic's values beyond our own 41 two-colour pairs was reproduced here at the time (update 2026-12-12: the three-colour shapes (4,4,2) and (4,4,3) were later reproduced numerically with separate code, ANS-148 §3, not refereed; the two-colour (8,6) is not reproduced). The torsion positions in §2 are inferred from field data, as the report says. The implication "Krstic's Conjecture 4 follows from the b = 2 strip" was rechecked for publication: the two closed forms agree for 0 <= a <= 399, both are rational series of bounded degree, and the strip agrees with `data/nu_table.csv` for 2 <= a <= 400. See `proofs/results_2026-12-12b.md`.
