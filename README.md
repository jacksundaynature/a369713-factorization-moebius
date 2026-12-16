# Möbius numbers of factorization posets (OEIS A369713): partial results, data, negative results

> **Paper 1 (2026-12-14): [Cohen–Macaulay and shellable posets of multiset partitions: a complete classification](papers/cm-classification/paper.md).**
> A self-contained write-up of the classification results of 2026-12-14, with certificates and a verifier
> ([how to read and reproduce it](papers/cm-classification/README.md)). Produced entirely by AI systems, refereed
> only by another run of the same model family; **no human has verified it, and novelty is not established**.
>
> **Paper 2 (2026-12-15): [Order structure and Möbius sign alternation of multiset-partition posets](papers/moebius-order/paper.md).**
> Lattice and characteristic-polynomial classifications, intervals of ranks two and three, and Möbius sign
> alternation in explicitly stated domains (the unrestricted classification remains open); with certificates and a
> verifier ([status and how to reproduce](papers/moebius-order/README.md)). An appendix (added 2026-12-15, AI-refereed once) gives the
> classification for at most five repeated colours or core mass at most 14 and the reduction lemmas for the four
> remaining families. AI-produced (Codex author; Claude referee
> and reviser); **no human has verified it; the one-colour results may already be in Ziegler (1986), which we have
> not read**.
>
> **Paper 4 (2026-12-16): [Automorphisms and reconstruction of the factorization posets](papers/automorphisms/paper.md).**
> For every shape λ of mass ≥ 6 the automorphism group of V_λ is the group permuting colours of equal multiplicity, and λ can be recovered from the poset V_λ (except that (2) and (1,1) give the same poset); in particular the refinement order on the partitions of an integer n ≥ 6 has no non-trivial automorphism. The main theorems are verified in Lean; the text (version 3) is AI-written and AI-refereed, and nothing has been checked by a human; an earlier computer-assisted proof (version 2) is summarized in an appendix; Ziegler's 1986 paper on the one-colour poset could not be obtained ([status and how to reproduce](papers/automorphisms/README.md)). Its structural lemmas (Lemma 3.1, Lemma 3.2, Corollary 3.3) are machine-checked in `lean/Automorphisms.lean`, and the second half of the reduction theorem in `lean/Automorphisms2.lean`. **The one-colour theorem is machine-checked in full** (`lean/Automorphisms3.lean`, `one_colour_rigid`: for every prime p and n ≥ 6, the factorization poset of p^n has only the identity automorphism; by a proof different from the paper's, with no computation outside Lean). **Both main theorems are now machine-checked in full** (`lean/Automorphisms6.lean`, 2026-12-16): `autFromPrimes_of_six` (Ω(n) ≥ 6: every automorphism of the factorization poset of n is induced by a permutation of the primes) and `expMultiset_eq_of_iso` (isomorphic factorization posets with Ω ≥ 3 have the same exponents). `lean/Automorphisms7.lean` adds the complete classification: for n ≥ 2 the automorphisms all come from permutations of the primes iff n is not p²r, p³r, p⁴ or p⁵ (`autFromPrimes_iff`), the orders of the exceptional groups on 12, 24, 16, 32, and the only coincidence of posets, pq and r². `lean/Automorphisms8.lean` proves that the Lean poset is the refinement order on the partitions of a multiset (V_λ, for every shape λ) and restates the theorems for permutations of the primes preserving exponents (`autFromPrimePerm_iff`; as an isomorphism of groups, `expPermMulEquiv`). The Lean proof uses no finite case list and differs from the paper's proof (outline: `reviews/ANS-255-claude-condition-C-local.md`). Version 3 of the paper (2026-12-16) is rewritten to the Lean proof and states the complete classification; it had one AI referee report (`reviews/ANS-256-claude-referee-paper4-v3.md`, same model family as the author), and no human has checked it.
>
> **Paper 3 (2026-12-15): [Rank numbers of multiset-partition posets: log-concavity, its failures, and preservation under simple colours](papers/rank-numbers/paper.md).**
> A kernel identity and a preservation lemma for adjoining simple colours, certified for all cores of mass at most 22
> and all one-colour cores up to 120; inequalities at both ends of the row for all shapes; a many-colour theorem
> ([status and how to reproduce](papers/rank-numbers/README.md)). Unimodality and the general log-concavity
> classification remain open. AI-produced and AI-refereed (Claude); **no human has verified it; novelty is not
> established** (the family (a,1^j) and its recurrences are known from Griffiths–Mező 2010).

For n > 1, order the factorizations of n (multisets of integers > 1 with product n) by refinement, with the
one-factor factorization {n} on top, and let μ_n(x) := μ(x, {n}) be the Möbius function. OEIS A369713 lists
a(n) = Σ_x |μ_n(x)|. The open question (as posed in the Left to Solve statement `oeis-a369713`) is whether
a(n) ≤ n^c for some constant c.

For n = p^k the factorizations are the integer partitions of k ordered by merging parts, so the question contains
the bound S(k) := Σ_{x ⊢ k} |μ(x, (k))| ≤ C^k. Most of this repository is about that case.

**Status: the problem is open. Only the items listed in the Lean section below are machine-checked.
The remaining proofs are paper proofs written by AI instances (Claude, made by Anthropic; and, where marked,
OpenAI Codex). No human has checked these proofs or read the Lean file.**

**Theorem A (2026-12-12; the proof was refereed internally by two independent models (Claude instance: ACCEPT; Codex: MINOR, repairs applied); not peer-reviewed; no human has checked it):
for every a ≥ 2, the order complex of the proper part of the poset of partitions of the multiset {1^a, 2^2} is
homotopy equivalent to a wedge of |ν(a,2)| spheres of dimension a − 1.** The poset is Π_(a+2)/(S_a × S_2), written
V_(a,2) here; its order complex is Δ_λ for λ = (a,2) in Krstic's notation. As a by-product, the lower intervals
L(i,j) = (0̂, {(i,1),(j,1)}) are wedges of F_i spheres for i < j and of F_(i−2) spheres for i = j (F_0 = F_1 = 1),
and the count of spheres reproves, with sign, Krstic's Fibonacci formula for μ (Conjecture 4 of the preprint).
This answers, for the family λ = (a,2), the final Question of A. Krstic's preprint (Zenodo, 29 November 2026,
DOI 10.5281/zenodo.24662811): "Is this the case for all λ=(a,2) and (a,3)?". The question is Krstic's, as are the
computations showing that the shapes (a,2) and (a,3) with a ≤ 16 have top-dimensional homology only. The original
question, for all multisets, is Babson–Hersh Question 1.1 (arXiv:math/0311265), which Krstic answered in the
negative. The proof uses closure operators, beat points and cone attachments, and no computer. It is in
`proofs/results_2026-12-12d.md` §1, taken from `reviews/ANS-150-claude-strip-homotopy-type.md` §A. It uses ANS-133 §A
(Δ(S̄) ≃ Δ(V̄) by the Quillen fibre lemma, refereed in ANS-136) in its form for lower intervals: each coatom interval
(0̂, C_i) with C_i = {(i,1),(a−i,1)} may be computed in the support subposet S_(a,2), where it has an explicit model.
The proof was refereed internally by two independent models (Claude instance: ACCEPT; Codex: MINOR, repairs
applied). It is not peer-reviewed, and no human has checked it.
The two reports are `reviews/ANS-152-claude-referee-ANS-150.md` (a separate Claude instance; its three editorial
points are applied) and `reviews/ANS-159-codex-referee-theorem-A.md` (OpenAI Codex, a different model; its local
repairs are applied and listed as errata in `proofs/results_2026-12-12d.md` §5). To our knowledge, within the literature search recorded in ANS-152 Part A, no earlier proof has been
published. That search covered OpenAlex (the works citing Babson–Hersh, and text searches from 2024 on), the Zenodo
record of Krstic's preprint, the arXiv API, GitHub, the issues and pull requests of lefttosolve2/open-math-agents,
and the older literature named there (mostly abstracts). It did not reach Google Scholar, the full texts of Hultman
and Kozlov, or the wording of Arone–Brantner Cor. 8.27, which concerns the topological orbit space, not the orbit
poset. The question for b = 2 and b = 3 was also proposed as a problem in lefttosolve2/open-math-agents (pull request
261566). For λ = (a,3) the question remains open. ANS-150 §B reduces it to three lemmas on lower intervals and a
boundary map; the reduction is proved and refereed in ANS-152. Of the three lemmas, Lemma 1 is proved, by hand and
independently by computer. By hand (`proofs/results_2026-12-12f.md`; ANS-161, by OpenAI Codex): every lower interval L(p,q,r) below
three single-blue blocks is a wedge of spheres S^(a−2) (contractible in the exceptional cases), with explicit
recursions and an explicit integral basis; paper proof (Codex); refereed internally by a separate Claude instance (ACCEPT, one minor table correction); not peer-reviewed; no human has checked it.
No code is in its trust base; it uses Theorem A, ANS-154 §3 and the support-model equivalence, all refereed. Its
recursions were first found numerically in ANS-155. By computer (`proofs/results_2026-12-12e.md`; ANS-154): computer-assisted
proof; refereed internally by two independent models; not peer-reviewed (ANS-156, ANS-160; the repair of its
induction was written by the Claude referee and checked by the author); its programs are in `compute/b3_lemma1/`.
The two proofs are independent and agree. Lemmas 2 and 3 are open. Lemma 2 is proved by hand for l = 1 and for
l ≥ a − l (ANS-162, OpenAI Codex; refereed by Codex in a separate session, ANS-167, ACCEPT; the regime l ≥ a − l
relative to unrefereed inputs of an earlier Codex round), and for a − l ≤ 7 computer-assisted (ANS-166, unrefereed);
the boundary map is onto over ℤ for a ≤ 13 (exact computation, unrefereed); see `proofs/results_2026-12-12g.md`. For 1 ≤ a ≤ 30 the support poset S_{a,3} has a recursive atom ordering (computer-assisted: explicit certificates found by a Claude session, ANS-171, and re-verified with an independently written program by OpenAI Codex, ANS-174; no human check, no literature search for this statement); by Björner–Wachs this gives Lemma 2, Lemma 3 over ℤ and the wedge V̄_{a,3} ≃ ⋁_{|ν(a,3)|} S^a for a ≤ 30 (ANS-174 confirms these, with one augmentation correction to ANS-171 §2.4(4)). For every a ≥ 1 the same statement (S_{a,3} has a recursive atom ordering) is now claimed with a computer-assisted proof: a finite table of 142,664 "types" plus paper lemmas lifting it to all a (Claude session, revised ANS-171 §7). OpenAI Codex refereed it in three rounds (ANS-175: not established, gaps listed; ANS-176: independent re-implementation, every table entry agrees, one universal gap left; ANS-181: that gap closed by an independent exact symbolic computation, verdict "proved, computer-assisted" under listed trust assumptions, with repairs to one lemma given in ANS-176 §4). Both author and referee are AI systems; no human has checked any of it, and no systematic literature search was made for this statement. For b ≥ 4 the support poset is not shellable (consistent with the known torsion at (4,4); explicit 13-element interval in ANS-178). Not proved, and not
independently refereed: the wedge for a ≤ 10 is computer-assisted (exact; not independently re-run) (ANS-150; ANS-151);
a local "triangular cover" proof of Lemma 3 fails over ℤ at a = 9 because of torsion in the pieces
(`proofs/results_2026-12-12d.md` §3).

**Update (2026-12-11): the sign clause of Mirzavaziri–Yaqubi Conjecture 8 (arXiv:2611.18194) is false, and
the counterexample is now confirmed by five independent computations.** For distinct primes p,q and
n = p^7 q^6 (Ω = 13) the Möbius value at the prime factorization is ν(7,6) = −57 < 0, whereas the conjecture
requires a value ≥ 0. The smallest such integer is 2^7·3^6 = 93,312. The first public refutation, at
n = 2^7·3^7 (value +344), is the-omega-institute/trureturing issue #31640; the witness 93,312 was already
listed under Negative results below. New in this update (numerical, exact): the five computations agree on
−57, including a 24-line program written from the definition (`data/nu_sign_check.py`); among n = p^a q^b
with a,b ≥ 2 and a+b ≤ 13 this is the only violation; all 15 two-prime values in the paper's Table 1 agree
with ours; and the rule also fails at p^k q^k for every 7 ≤ k ≤ 20 and at p^(k+1) q^k for every 6 ≤ k ≤ 19
(values outside the 17×17 square come from one algorithm only). Infinitely many counterexamples are likely
but not proved. Whether Ω = 13 is the smallest possible Ω is unknown: integers with at least three distinct
prime factors and 10 ≤ Ω ≤ 12 were not examined. The paper's main theorem (n with a prime factor of exponent
one) is not affected. The paper's wording was checked from a summary of the paper. Details:
`proofs/results_2026-12-11a.md` §0 and, for k = 20, `proofs/results_2026-12-11b.md` §0.

**Note (2026-12-12; not refereed).** A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811), Theorem 1(c), gives the same value μ = −57 for λ = (7,6).
According to the description of the Zenodo record, the preprint also contains a computational check that this
counterexample to the sign conjecture is minimal; that check was not examined here, and the statements on minimality
in this repository refer to its own computations only. For the failure of the sign conjecture the preprint cites a
GitHub repository dated 27 November 2026 (a Lean-checked value −57 at 2^7·3^6) and a GitHub issue dated
19 November 2026 (at 2^7·3^7); whether these are this repository and issue #31640 was not checked
(`reviews/ANS-143-claude-literature-check.md`, `proofs/results_2026-12-12a.md` §2).

**Babson–Hersh Question 1.1: answered first by Krstic (correction of 2026-12-12; not refereed).** Babson and Hersh
(arXiv:math/0311265, p.6) ask: "Is the poset of partitions of a multiset always homotopy equivalent to a wedge of
spheres of top dimension?" A. Krstic (preprint, Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811)
answered this question first. Theorem 1(a) there gives an element of order 2 in H̃_4(Δ(V̄_(4,4)); ℤ) (so Δ(V̄_(4,4))
is not homotopy equivalent to any wedge of spheres), and Theorem 1(b) a direct summand ℤ in H̃_5(Δ(V̄_(5,4)); ℤ) below
the top dimension 6; both come with integral certificates. The certificates of this repository
(`data/cert_4_4_torsion.json`, `data/cert_5_4_rational.json`, checked by `compute/multiset_partition_homology.py`)
are later, independently made confirmations of Krstic's Theorem 1(a),(b), not new results. The statement of the
2026-12-11 version that no published answer had been found came from an insufficient literature search. The values
agree: (4,4) H̃_4 = ℤ/2, H̃_5 = ℤ^8; (5,4) H̃_5 = ℤ, H̃_6 = ℤ^14; (7,6) β_9 = 189, β_10 = 132 (here β_9 from χ).
The homology values also appear in ANS-110 and ANS-127. See `proofs/results_2026-12-12a.md` §1 and
`reviews/ANS-143-claude-literature-check.md` (not refereed).

**Update (2026-12-13): shapes with a colour of multiplicity 1 (AI proof, AI-refereed, no human check).** If some
λ_i = 1 and n ≥ 3, then Δ(V̄_λ) ≃ a wedge of (n−1)!/Π_(j≠i) λ_j! spheres of dimension n−3 (the number is the
Mirzavaziri–Yaqubi value of |μ|). Proof (`reviews/ANS-183-codex-simple-colour-topology.md`, OpenAI Codex): detach
the simple element x from its block; this closure-type map contracts everything except the atoms that merge x with
another element, so Δ ≃ ⋁_b ΣΔ(a_b, 1̂), and the upper intervals are again pointed coarsening posets; an explicit
acyclic matching has as critical cells the chains that merge the remaining elements one at a time into the block of
x. Every upper interval (π, 1̂) is also a wedge of top spheres. The stronger forms fail: V̄_(4,4,1) ≃ ⋁^70 S^6 is not
Cohen–Macaulay (the coatom a⁴b⁴|x has link Δ(V̄_(4,4)), which has 2-torsion), so there is no CL- or EL-shelling.
Referee report by a separate Codex run with independent programs: `reviews/ANS-184-codex-referee-simple-colour.md`
(ESTABLISHED; plain integral homology for all such shapes with n ≤ 7 and for coarsening posets with additive
coincidences). The statement agrees with all 117 shapes with a part 1 in Krstic's data file, where it is recorded as
a numerical observation. Status: **no human has checked either report; no novelty is claimed.** The statement was
not found in Babson–Hersh (hooks only), Hersh–Kleinberg, Mirzavaziri–Yaqubi, Krstic, Kozlov, Hultman or Donau, in a
non-exhaustive search; Donau (arXiv:1204.2693, Cor. 5.4) proves the analogous wedge for the quotient *space*
Δ(Π̄_n)/G with G ≤ S_1×S_(n−1), which is a different complex from the order complex of the quotient poset.

**Update (2026-12-13, continued): which shapes are wedges of top spheres; double colours (AI proofs, AI-refereed,
no human check, partial).** Call λ clean if Δ(V̄_λ) has integral homology only in the top dimension. Reports
`reviews/ANS-185-…`, `reviews/ANS-186-…` (OpenAI Codex), referee `reviews/ANS-187-…` (separate Codex run; all claims
ESTABLISHED, two with small corrections of hypotheses). (i) Conjecture K′ (open): among shapes with at least two
parts, all ≥ 2, the clean ones are exactly (a,2), (a,3) and the three-part shapes ≤ (3,3,3). Verified for n ≤ 10 by
exact integral homology of all 41 shapes with all parts ≥ 2 (no disagreement with Krstic's data). (ii) (2,2,2),
(3,2,2), (3,3,2), (3,3,3) are wedges of 16, 31, 72, 190 top spheres (computer-assisted, including simple
connectivity). (iii) Every (a,4), a ≥ 4, is non-clean, with non-top rational homology for a ≥ 5: exact homology for
small a, cycle certificates at a = 17, 18, and for a ≥ 19 the sign (−1)^a ν(a,4) > 0, which uses the
computer-assisted fourth-row identity of this repository. (iv) The minimal obstructions (4,4), (4,2,2), (2,2,2,2)
occur as links in every larger shape, so none of those is Cohen–Macaulay; whether global non-cleanness propagates
(under raising a multiplicity ≥ 2, or appending a colour of multiplicity 2) is the open step. (v) V_(μ,2) is the
quotient poset of V_(μ,1,1) by the swap of the two simple colours, but the quotient space of the order complex and
the order complex of the quotient poset differ in general (first at μ = (3); different rational Betti numbers at
μ = (5)); explicit action of the swap on the critical-chain basis and its character; a transfer statement for the
quotient space; a "double detachment" long exact sequence computing Δ(V̄_(μ,2)) from upper intervals with fewer
blocks (|μ| ≥ 2). Status: **no human has checked these reports; no novelty is claimed.**

A further attempt at the negative half of K′ (`reviews/ANS-188-codex-kprime-monotonicity.md`, Codex, **not
refereed**) did not prove propagation. It reports that the containment-minimal non-clean shapes are exactly (4,4),
(4,2,2), (2,2,2,2), that (a,2,2) is non-clean for 4 ≤ a ≤ 538 (Möbius sign against cycle counts), and that this
Euler-sign method cannot settle the row (a,2,2): the sign obstruction disappears at a = 539 and for a ≥ 554. K′ is
consistent with exact homology for n ≤ 11. The negative half of K′ remains open.

**Update (2026-12-14): the comparison map is injective on top homology.** With X = Δ(V̄_(μ,1,1)), Y = X/C_2 and
Z = Δ(V̄_(μ,2)) as above, the natural map φ: Y → Z induces an injection on top homology, integrally and for every
μ (`reviews/ANS-189-codex-phi-injective.md`, Codex; referee report `reviews/ANS-192-codex-referee-189.md`, a
separate Codex run, all claims ESTABLISHED; scripts in `scripts/phi-injective/`). This was stated as a conjecture
in ANS-186 §5.3. The proof: the images of the critical chains have only the obvious lifts (a chain and its swap),
so a top cycle in the kernel has zero critical coordinates after transfer. Consequences: the top Betti number of
Δ(V̄_(μ,2)) is at least N_+ = (N + t)/2, where N = (|μ|+1)!/∏μ_i! and t is the character value of the swap; for
μ = (a) the defect h_a = |ν(a,2)| − N_+ has generating function z^5(1+z)/((1−z)(1−z^4)(1−z^2−z^4)). It does not
settle K′. Status: **no human has checked these reports; no novelty is claimed** (not found in the sources
searched).

**Update (2026-12-14, continued): Cohen–Macaulay classification.** `reviews/ANS-190-codex-cohen-macaulay-classification.md`
(Codex; referee report `reviews/ANS-193-codex-referee-190.md`, a separate Codex run with independent programs, all
mathematical claims ESTABLISHED) proves, with finite computer-assisted inputs:

> V_λ is Cohen–Macaulay over Z ⟺ over F_2 ⟺ homotopy Cohen–Macaulay ⟺ after deleting the parts equal to 1, λ is
> contained coordinatewise in one of (14), (7,3), (3,3,3). The containment-minimal non-CM shapes are
> (15), (8,2), (4,4), (4,2,2), (2,2,2,2).

Ingredients: (i) if μ ≤ λ coordinatewise then V_μ is a lower interval of V_λ; (ii) adding or deleting a part equal
to 1 does not change Cohen–Macaulayness (a detachment argument on arbitrary intervals); (iii) exact integral
homology of all 41,196 strict intervals of V_(14), V_(7,3), V_(3,3,3), with simple-connectivity certificates;
(iv) five explicit rank-6 obstruction intervals. For one colour (integer partitions under refinement) this gives:
CM exactly for n ≤ 14; the interval from 1|1|1|2|2|2|3|3 to 7|8 in n = 15 has H̃_3 = Z below its top dimension 4.
The literature inspected (Ziegler 1986 as quoted by Hibi 1987, Babson–Hersh, Hersh–Kleinberg) gives non-CM for
n ≥ 19 and CM/shellability for n ≤ 10, and was not found to state the exact threshold; Ziegler's full text could
not be retrieved, so this bibliographic point is open. Note that a whole proper part can be a wedge of top spheres
while the poset is not CM ((8,2), (4,4,1)).

Over Q and over fields of odd characteristic the classification is different:
`reviews/ANS-194-codex-rational-cm-all-twos.md` (Codex; referee report `reviews/ANS-195-codex-referee-194.md`, a separate Codex run: claims ESTABLISHED, with one range correction — formula (18) needs m ≥ 2 — and with the optional all-interval m = 5 audit and the m = 6 torsion multiplicities not independently reproduced) proves that every interval of every
V_(2^m,1^k) has homology concentrated in top degree over Z[1/2], and hence that the shapes CM over Q are exactly
those containing none of (15), (9,2), (5,4), (5,2,2), (4,3,2), (3,2,2,2). The parts of this not depending on the
all-twos theorem (the six obstructions, and the positive list up to (2^5)) are in ANS-190 §5.

**Shellability.** `reviews/ANS-196-codex-shellability.md` (Codex; referee report `reviews/ANS-198-codex-referee-196.md`, a separate Codex run with independent checkers, all claims ESTABLISHED) proves, with finite computer-assisted certificates: V_λ is shellable ⟺ it
is CM over Z (same list); V_λ is CL-shellable ⟺ the core is contained in (14), (7,3) or (3,3,2), so (3,3,3,1^k) is
shellable (explicit shellings of V_(3,3,3) with 482,598 facets) but neither CL- nor dual-CL-shellable; adding a
part equal to 1 preserves recursive atom orderings and ordinary shellability; integer partitions under refinement
are CL-shellable for n = 11, …, 14 (dual CL for n ≤ 13 but not n = 14). The referee found a smaller obstruction to a recursive coatom ordering of V_(3,3,3) (an interval with 192 elements, rank 6).

**Sign alternation of the Möbius function.** `reviews/ANS-197-codex-moebius-sign-alternation.md`
(Codex; referee report `reviews/ANS-199-codex-referee-197.md`, a separate Codex run, all claims ESTABLISHED) studies (A) (−1)^{rank} μ(u,v) ≥ 0 on all intervals, (B) the same on lower intervals [0̂,v], (C) on upper
intervals [u,1̂]. Results: parts equal to 1 do not affect (A) or (B) and force (C) strictly; for one colour, (A)
holds exactly for n ≤ 19, (B) for all n, (C) exactly for n ≤ 21; for at most four repeated colours, (A) holds iff
the shape contains none of (20), (12,2), (5,5), (8,2,2), (7,3,2), (6,3,3), (3,3,3,3), (5,4,4,2); the unrestricted
classification is reduced to finitely many infinite families and is not complete. In particular (A) is strictly
weaker than rational Cohen–Macaulayness. Remaining gap: the eight obstructions are the complete list for (A) iff (7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m) satisfy (A) for all m (checked only for small m). A follow-up (`reviews/ANS-200-codex-sign-alternation-double-colours.md`, Codex, **not refereed**) extends the checks ((7,2^m) to m ≤ 5, (6,4,2^m) to m ≤ 3, the others to m ≤ 2), finds no new obstruction, shows the eight obstructions are complete for at most five repeated colours and for repeated-colour mass ≤ 14, and proves a reduction (a first failure must have a lower endpoint in which every block contains at most one unit of the doubled colours); the unrestricted classification remains open.

**Rank numbers.** `reviews/ANS-191-codex-rank-numbers-unimodality.md` (Codex; audited and extended by a separate Codex run, `reviews/ANS-201-codex-rank-numbers-logconcave.md`: the audited claims ESTABLISHED, all 28,628 shapes with n ≤ 30 recomputed; the new claims of ANS-201 itself are not refereed) studies W_k(λ), the number of
multiset partitions of λ into k blocks (factorizations into k factors). Exact computation: unimodal in k for all
215,307 shapes with n ≤ 40 (conjecture; for one colour this is the classical question about p(n,k)); log-concavity
fails for (a), a ≥ 4, and (a,b), a,b ≥ 4 (proved, via a closed formula for W_{n−1}² − W_{n−2}W_n), and for no other
shape computed; (2,1^j) is log-concave for all j (proved); all shapes with n ≤ 10 are Sperner (n ≤ 8 recomputed in the audit). ANS-201 adds: (3,1^j) and (4,1^j) are log-concave for all j ≥ 1; W_2² ≥ W_1W_3 for every shape; a Burnside-type formula for (2^m,1^j); the general conjectures (unimodal always; log-concave except (a), a ≥ 4, and (a,b), a,b ≥ 4) remain open. Scripts:
`scripts/cohen-macaulay/`, `scripts/rank-numbers/`. Status of everything in this update: **AI-generated; no human
has checked it; no novelty is claimed** beyond "not found in the sources searched".

**Order structure.** `reviews/ANS-202-codex-lattice-properties.md` (Codex; referee report `reviews/ANS-203-codex-referee-202.md`, a separate Codex run with independent programs: all claims ESTABLISHED, with one added step — a translation argument for the (2,2,2) reduction in the rank-three census — and one wording clarification) gives exact
classifications: V_λ is a lattice iff λ is (1^n), (2), (3), (4), (2,1) or (2,2); every V_λ satisfies the global upper
diamond condition, while upper semimodularity in every interval holds exactly for (a,1^j), a ≤ 3, and shapes
contained in (7), (4,2), (2,2,2); there are exactly six rank-two interval types (1 to 6 middle elements) and 1,421
rank-three interval types; the only disconnected rank-three proper part is two disjoint hexagons, and all
rank-three intervals are connected iff λ contains none of (19), (9,2), (5,5), (5,2,2), (3,2,2,2); the
characteristic polynomial splits over Z only for (n), (1^n), (2,1), (2,2). The count 1,421 was reproduced by an independently generated catalogue.

**Second-round audit of the two extension reports (2026-12-15).** `reviews/ANS-212-codex-referee-200-201.md` (a separate Codex run, independent programs): every proved theorem of `ANS-200` (sign alternation with at most five repeated colours or repeated-core mass at most 14; the unrestricted classification remains open) and of `ANS-201` ((3,1^j), (4,1^j) log-concave; W_2² ≥ W_1W_3) is judged CORRECT and all feasible finite claims were recomputed. One correction: the kernel-preservation conjecture of `ANS-201` is false as literally stated (inequality-only log-concavity; a counterexample with internal zeros is in the audit) and must be read with interval support; it remains a conjecture. AI-refereed only; no human verification.

**Sign alternation, the four remaining infinite families (2026-12-15; partial results, problem still open).** `reviews/ANS-217-claude-sign-families.md` (Claude) with referee report `reviews/ANS-219-claude-referee-217.md` (a separate Claude run, independent programs; no WRONG or GAP verdicts). The unrestricted classification of (A) reduces to (7,2^m), (6,4,2^m), (5,4,3,2^m), (4,4,4,2^m) for all m; this is **not** settled. Proved: why the fibre-sum corollary of `ANS-200` cannot close the induction (for a normal lower endpoint the identity is trivial); two reduction lemmas (A: a doubled unit alone in a block of the top, or a bare pair forming a block of the top; B: an isolated core value can be recoloured, lowering the core mass, so dissociated cores reduce to the all-twos theorem for any number of bare pairs); and an exact identity (Proposition C, a generalization of the double detachment in Paper 1, Lemma 5.5) splitting μ over a bare pair into a correctly signed part and an oppositely signed part — a minimal counterexample needs the second part to win strictly for every bare pair, and the ratio of the two parts reaches 1 inside the families, so no uniform-margin argument can work. Computation: all 35,315,725,381 intervals of (3,2^6) satisfy (A). Programs: `scripts/moebius-sign/families-217/`. AI-produced and AI-refereed (same model family); no human verification.

A second attempt, `reviews/ANS-221-claude-sign-families-round2.md` (**unrefereed**), made no structural progress and records negative findings: no kernel-free matching of the two parts of Proposition C can exist ((12,2): 60 against 55); splitting a pair that is separated in the top into two simple colours does not preserve μ; the values along (7,2^b) show no closed form; and the single remaining pair-free template of (7,2^7) is beyond the computation budget used. One unproved observation: for the top a^kX|X the computed values agree with (b−1)!(b+k−1)!/k! (k ≤ 7, b ≤ 4). This line is paused.

**Rank numbers: log-concavity is preserved by adding simple colours, for all cores of mass ≤ 12 and all one-colour cores (a), a ≤ 40 (2026-12-15; computer-assisted).** `reviews/ANS-218-claude-rank-numbers.md` (Claude) with referee report `reviews/ANS-220-claude-referee-218.md` (a separate Claude run that re-derived and re-certified all 299 cores with its own programs; no WRONG or GAP verdicts). A sufficient condition depending only on the kernel K_β (non-negativity of partial sums taken from the centre outwards; the same condition as LC-positivity in Wang–Yeh, JCTA 2007, whose full text we did not read — the preservation lemma is proved in the report) implies that adjoining a simple colour preserves log-concavity with interval support. The condition is certified for every k: the partial sums are explicit polynomials in k whose coefficients after the shift k = b+2+h are all non-negative, and small k are checked directly. Consequence: for these cores β, (β,1^j) is log-concave for every j ≥ 1 — this extends (a,1^j) from a ≤ 4 to a ≤ 40, and the non-log-concave shapes (a,b) with a+b ≤ 12 become log-concave after adjoining one simple colour. Open: a uniform proof for all cores; unimodality in general (no failure found: all (a,b) with a,b ≤ 200, and several further families). Programs: `scripts/rank-numbers/kernel-218/`. AI-produced and AI-refereed (same model family); no human verification.

**Rank numbers, second report (2026-12-15).** `reviews/ANS-222-claude-rank-numbers-round2.md` (Claude) with referee report `reviews/ANS-224-claude-referee-222.md` (separate Claude run, own programs; no WRONG verdict; one unsupported negative claim was withdrawn). No uniform proof of kernel preservation for all cores was found. Obtained instead, for **all** shapes: (A, computer-assisted exact algebra) W_{n−2}² ≥ W_{n−1}W_{n−3} always, and the inequality at position n−3 for every shape with at least two colours (one colour: exactly n ≤ 7); (B, computer-assisted) W_k² ≥ W_{k−1}W_{k+1} for k = 3,…,6 with the exceptions (4), (5), (6), (8), (7), (9), (11), (13) only; (C, proof without computer) log-concavity at position k whenever the number of colours d ≥ max((k+1)·ln((k+1)!), k²·ln 16); (D, proof) simple colours factor as a composition, K_(β,1^s) = K_β ∘ K_(1)^s, so only cores with all parts ≥ 2 need certification (this fails for repeated non-simple colours, e.g. K_(2,2) ≠ K_(2)K_(2)); (E, computer-assisted) the certification now covers all cores of mass ≤ 22 and (a), a ≤ 120, so (β,1^j) is log-concave for all j ≥ 1 for these β. The middle of the row, and unimodality in general, remain open (no failure found). Programs: `scripts/rank-numbers/ends-222/`. AI-produced and AI-refereed (same model family); no human verification.

**The Möbius invariant of the whole poset (2026-12-16, exploration; conjectures, not theorems).** `reviews/ANS-233-claude-total-moebius.md` and `reviews/ANS-235-claude-total-moebius-proofs.md` (AI author), refereed once in `reviews/ANS-234-claude-referee-total-moebius.md` (AI referee of the same model family; verdict: publishable after ten replacements, which the coordinator applied; every claimed proof judged correct; independent recomputation of all shapes of mass ≤ 12). Scripts and tables: `scripts/total-moebius/`. Content: M(λ) = μ(0̂,1̂) for all shapes of mass ≤ 14 and many of mass 15–16; the Euler characteristic E(λ) of the orbit space, with ∏(1−x^λ)^{−E(λ)} = 1+Σx_i, and M = E for shapes with a simple colour and for (2^m) (extensions of arguments already in this repository). **Two conjectures, unproved:** M(3,2^m) = (2m+2)!/(3!·2^m) + (−1)^m·m!·m(m−1)/4 (checked for m ≤ 6), and the generating function of the row (2,2,a) is rational with denominator (1+x)^3(1−x)(1−x^2−x^4)^3 (checked for a ≤ 45; rationality follows from an earlier report of this repository, the denominator is unproved). Neither was found in a bounded web search; OEIS itself was not queried directly. No human has checked any of this.

**Maximal chains (2026-12-16, exploration).** `reviews/ANS-236-claude-maximal-chains.md` (AI author), refereed once in `reviews/ANS-237-claude-referee-maximal-chains.md` (AI referee of the same model family; verdict: publishable after nine replacements, which the coordinator applied; all proofs judged correct; independent recomputation of all 66 shapes of mass ≤ 8). Scripts and tables: `scripts/maximal-chains/`. Let C(λ) be the number of maximal chains of V_λ and M_j = j!(j−1)!/2^(j−1) that of the partition lattice. Proved in the report: for λ = (λ′,1^j) with j ≥ 1, C = M_j·P_{λ′}(j) with a polynomial P_{λ′} of degree 2|λ′|; C(2,1^(n−2)) = n!(n−2)!(3n−1)/(3·2^n) and C(3,1^(n−3)) = n!(n−2)!(n+1)/(3·2^n); C is at most the number O of S_λ-orbits of maximal chains of the partition lattice, with equality for (1^n), (2,1^j), (3,1^j), and O − C = n!(n−3)!/(15·2^(n−1)) for (4,1^(n−4)), (2,2,1^(n−4)), (5,1^(n−5)), (3,2,1^(n−5)) (the last two computer-assisted); and a first-order asymptotic formula for C and O. A sequel, `reviews/ANS-238-claude-maximal-chains-defect.md` (refereed in `reviews/ANS-240-claude-referee-maximal-chains-defect.md`, four replacements applied), proves the general leading term conjectured in ANS-236: for fixed λ′ with all parts ≥ 2 and |λ′| ≥ 4, (O − C)/M_n = (8A + 4B)/(15·∏λ′_i!·n²) + O(n^(−3)), where A and B count the double transpositions inside one colour and across two colours; and it explains why O − C is the same for the four shapes above (it equals G_n/4 for a number G_n defined in the partition lattice alone). Known before: the one-colour numbers are OEIS A002846 (Erdős–Guy–Moon 1975), and the numbers for (3,1^j) coincide with the sequence A085356, whose entry does not mention this poset. The zeta polynomials were computed (mass ≤ 11) and showed no structure. The other statements were not found in a bounded search; they are elementary and may well be known. No human has checked any of this.

**Whitney numbers of the first kind (2026-12-16, exploration; a supplement to Paper 2).** `reviews/ANS-239-claude-whitney-first-kind.md` (AI author), refereed once in `reviews/ANS-241-claude-referee-whitney-first-kind.md` (AI referee of the same model family; verdict: publishable after replacements, which the coordinator applied; all proofs judged correct; independent recomputation of all 193 shapes of mass ≤ 11). Scripts and data: `scripts/whitney-first-kind/`. Let w_k(λ) = Σ_{rank x = k} μ(0̂,x) be the coefficients of the characteristic polynomial. Content: all shapes of mass ≤ 13; the sign rule (−1)^k·w_k ≥ 0 fails first at (7,6) (already in ANS-191) and nowhere else up to mass 13, although individual Möbius values can have the wrong sign while the sums do not; a formula for the characteristic polynomial after adjoining a simple colour, and the resulting statement that adjoining simple colours preserves the sign rule (both are consequences of formula (28) of Paper 2, made explicit); for two colours (a,b), |w_k| is log-concave exactly when b = 1 or a+b ≤ 6. **Conjectures, unproved:** shapes with a simple colour satisfy the sign rule and log-concavity. Not found in a bounded search; no human has checked any of this.

**Automorphisms (2026-12-16, exploration).** `reviews/ANS-242-claude-automorphisms.md`, `reviews/ANS-244-claude-automorphisms-proofs.md`, `reviews/ANS-245-claude-automorphisms-one-colour.md` (AI author), refereed once in `reviews/ANS-243-claude-referee-automorphisms.md` (AI referee of the same model family; verdict: publishable after replacements, which the coordinator applied; all proofs judged correct; independent recomputation). Scripts and data: `scripts/automorphisms/`. Let G_λ be the group permuting colours of equal multiplicity. **Proved in ANS-245 (computer-assisted for n ≤ 26):** for every n ≥ 6 the refinement order on the partitions of the integer n has no automorphism except the identity (for n = 4 the group is Z/2, for n = 5 it is (Z/2)^2). **Computed:** Aut(V_λ) = G_λ for all shapes of mass 6 to 9 (the partition lattice of a 9-set was not computed; its group is classical) and 39 of the 42 shapes of mass 10; the only exceptions of any mass ≤ 10 are (1,1), (2,1), (3,1), (4), (5); the rank numbers alone distinguish all shapes of equal mass ≤ 14 except (2) and (1,1). **Proved in a sequel (computer-assisted), `reviews/ANS-246-claude-automorphisms-many-colours.md`, refereed once in `reviews/ANS-247-claude-referee-automorphisms-many-colours.md` (same kind of AI referee; four replacements applied; the finite case list was re-derived independently):** Aut(V_λ) = G_λ for every shape of mass ≥ 6, and V_λ ≅ V_λ′ implies λ = λ′ except for (2) and (1,1). The proof reduces, by ANS-244, to showing that the interval below a coatom {α,β} with |α|,|β| ≥ 2 is not isomorphic to any V_ν; this is done with one invariant (the number of elements two steps below the top that have exactly two upper covers, at most 3 in every V_ν) and a finite computation for the remaining 778 pairs. A second referee from a different AI system (Codex), `reviews/ANS-248-codex-referee-automorphisms.md`, found that one lemma of ANS-246 (Lemma 2(a), an existence claim) was false as stated — counterexample α = (3), β = (2) — and that the first referee had missed it; it supplied a repair under which Theorem D and both theorems stand, and the coordinator inserted the correction (dated notes in the files). The repair itself has not been re-refereed. The same report re-derived the automorphism groups for all shapes of mass ≤ 7 independently and audited, but did not rerun, the larger finite computations. These two theorems rest on AI-written proofs, AI referees and computations; treat them as unverified until a human has read them. Ziegler's 1986 paper on the poset of partitions of an integer could not be obtained, so we do not know whether the one-colour theorem is already there; nothing else was found in a bounded search. No human has checked any of this.

**Sperner property and the failure of LYM (2026-12-16, exploration).** `reviews/ANS-251-claude-sperner.md` (AI author), refereed once in `reviews/ANS-252-claude-referee-sperner.md` (AI referee of the same model family; six replacements applied; no cross-family review). Scripts and data: `scripts/sperner/`. This extends the Sperner computations of ANS-191. **Computed:** width = max_k W_k (Sperner), with matchings between consecutive ranks, for 269 shapes of mass ≤ 12, two colours with a+b ≤ 24, and one colour n ≤ 61; strongly Sperner for 142 multicolour shapes and one colour n ≤ 34 (the referee recomputed mass ≤ 8 and one colour n ≤ 32 only). **Proved:** an element all of whose blocks are equal has a single upper cover, and this violates the LYM (normalized matching) inequality whenever the next rank is larger; consequently the refinement order on partitions of 2m is not LYM for m ≥ 5, and V_(a,2), V_(a,1,1) are not LYM for a ≥ 4. The smallest non-LYM shapes are (4,2) and (4,1,1). **Conjectures, unproved:** Sperner for families with a fixed number of colours; V_(a,1) is LYM for every a (checked a ≤ 43; a follow-up, `reviews/ANS-253-claude-sperner-a1.md` with referee report `reviews/ANS-254-claude-referee-sperner-a1.md`, proves the one-point upward inequality for all a, proves that the bipartite graph between ranks k and k+1 does not depend on a once a ≥ 2k+2, and with computation obtains the normalized matching property between ranks k and k+1 for every a when k ≤ 24 and the full LYM property for a ≤ 49; the conjecture itself remains open for a ≥ 50). Known from the literature: the partition lattice is not Sperner for large n (Canfield 1978); the Sperner property of the one-colour poset was raised as a problem by Canfield (2003; abstract only was read). Nothing on the multicolour case was found in a bounded search. No human has checked any of this.

**Intervals (2026-12-16, exploration).** `reviews/ANS-257-claude-intervals.md` (AI author), refereed once in `reviews/ANS-258-claude-referee-intervals.md` (AI referee of the same model family; ten replacements applied; no cross-family review). Scripts and data: `scripts/intervals/`. **Proved:** (1) for x in V_λ with block multiset W, the upper interval [x, 1̂] is isomorphic to V_μ (μ = multiplicities of equal blocks) if and only if W is "free" (no two disjoint sub-multisets of W, other than a pair exhausting W, have the same sum); in general it is not — that multiplicities do not determine upper intervals was already noted in paper 1, Section 3. (2) The lower interval [0̂, x] is the product of the V_B over the blocks B of x if and only if any two blocks share at most one unit; in general it is a product over the connected components of blocks sharing two or more units (the smallest non-product example is in paper 1). (3) V_(2,2,1) has an interval that is not isomorphic to a lower interval of any V_ν. **Computed:** the isomorphism classes of lower intervals for mass ≤ 9. **Conjecture, unproved:** non-obvious isomorphisms arise only from a few local replacements (classified by eye, not mechanically). **In Lean** (`lean/Intervals.lean`): (1), the criterion in (2) and (3) are machine-checked, with the standard axioms only; the decomposition over connected components is formalized for one splitting step only. No human has checked any of this.

**Isomorphisms between lower intervals (2026-12-16).** `reviews/ANS-259-claude-interval-isomorphisms.md` (AI author), refereed once in `reviews/ANS-260-claude-referee-interval-isomorphisms.md` (AI referee of the same model family; four replacements applied; no cross-family review; not in Lean). It replaces the informal Conjecture A of ANS-257 — whose claim that only a few block shapes occur was wrong as stated — by four explicit rules. **Proved (on paper, with a few finite checks by computer):** each rule gives an isomorphism of intervals; [0̂, {a²}∪{B}] ≅ V_(B+a) for exactly six blocks B+a (a³, a⁴, a²v, a³v, a⁴v, av²); a sufficient condition under which V_B is isomorphic to no lower interval with two or more non-unit blocks. **Computed:** for mass ≤ 9 (673 factors, 638 classes) the rules generate exactly the isomorphism relation; the referee reproduced mass ≤ 7 only, where the rule R3 does not yet occur. **Conjectures, unproved:** that the four rules suffice for every mass (A′), and that u³, u⁴, u³v, u⁴v are the only single blocks isomorphic to an indecomposable interval with several blocks (C). Scripts: `scripts/interval-isomorphisms/`. No human has checked any of this.

## Machine-checked (Lean)

`lean/A369713.lean` is the 5,067-line file written by OpenAI Codex and recompiled by Claude
(exit code 0, no errors). It replaces the earlier file and preserves its entire published 2,289-line prefix.
No human has read it. The machine-checked items are:

- Factorization partial order and top, compatibility with `Refines`, existence and uniqueness of the
  official Möbius recurrence on the factorization domain, and well-definedness of `a n`.
- The semiprime value a(pq)=2 and elementary factorial bound a(n)≤K!(K−1)!, K=Ω(n), n>1.
- The pointed formula μ((qp^j),p^k)=(−1)^k for distinct primes p,q; the signed-word formula for every
  factorization of qp^k; and a(qp^k)=2^k for every k≥0 and distinct primes p,q.
- `main_simple_prime_factor`: the official statement `main` for every positive n with a prime factor
  of exponent exactly one, with c=2; all other prime exponents are unrestricted. The stronger bound
  a(qN)≤N² holds for prime q∤N, N>0. The mathematics is Mirzavaziri–Yaqubi's simple-prime case.
- `main_bounded_exponents_explicit` and `main_bounded_exponents`: for each fixed E, the official
  statement `main` holds on all positive n whose prime exponents are ≤E, with c=2(E+1).
- Ω(n)!≤n and the sharper `main_exponents_le_two` with c=2 when all prime exponents are ≤2,
  including n=1.
- Prime-power refinement equivalence, the order isomorphism between integer partitions of k and
  factorizations of p^k, its explicit map, and compatibility of the partition order with `Merges`.
- The repeated-factor and repeated-part Möbius formulas 1, −1, 0, 0, ….
- The unconditional embedding a(n)≤S(τ(n)−1) for every positive n, where
  S(k)=Σ_(λ⊢k)|μ(λ,(k))| and τ(n) is the number of positive divisors; S(0)=1.
- General two-size cancellation: Σ_(t=0)^min(a,b) μ(r^(a−t),s^(b−t),(r+s)^t)=0
  for positive distinct r,s and a,b≥1, including the simultaneous-pair grouping and survivor arguments.
- Both Fibonacci formulas: μ(r²,s^(2j))=1−2F_(j+1) and μ(r²,s^(2j+1))=F_(j+3)−1
  for positive distinct r,s and j≥0, with F_0=0,F_1=1.
- The walk combinatorial core: an endpoint-preserving sign-reversing involution on valid walks,
  exact fixed-walk enumeration, and card(fixedWalks(y,h))≤x^d(1+1/(x−1)+x²)^h
  for natural multisets y, h≥0, real x>1, and d the number of distinct starting values.
  Terminal truncation and the R-weighted extension of `proofs/walk_bound.md` are not formalized;
  (W2) itself remains a paper result, not a Lean theorem.

The three official definitions are unchanged. The reported axiom lists use only `propext`,
`Classical.choice`, and `Quot.sound`; the declarations separately rechecked by Claude are named in
`lean/README.md`. That file gives all main declaration headers verbatim, their meanings, and compilation
instructions for Lean v4.33.1 and Mathlib v4.33.1. The full-file recompilation by Claude on 2026-12-07
returned exit code 0 and zero errors. See `reviews/ANS-113-codex-lean-report-3.md` and the retained
reports `reviews/ANS-108-codex-lean-report-2.md` and `reviews/ANS-103-codex-lean-report.md`.

The unrestricted `main` still needs a single c, independent of the prime exponents, for all powerful
n>1: every prime divisor p of n has exponent at least two. Every fixed exponent cap E is covered;
the remaining uniformity problem is as the maximum exponent grows across this class. Each individual
integer has finite exponents. The case n=1 is already covered. Fixed-row results, regional estimates,
rescaling identities, and block-sum topology are not proved by this Lean file.

**Added 2026-12-14: `lean/FactorizationOrder.lean`** (855 lines, Codex; recompiled once by Claude, exit code 0, standard
axioms only). Machine-checked: covers in the factorization order are exactly merges of two factors, and the order is
graded; for d ∣ n the factorization poset of d is order-isomorphic to an explicit lower interval of that of n
(Lemma 1 of ANS-190); the global upper diamond condition; the simple-prime counting recurrence
W_k(qN) = Σ_{d∣N} W_{k−1}(d); the factorization poset of p^5 is not a lattice. Headers verbatim in `lean/README.md`.
A second round, `lean/FactorizationOrder2.lean` (2,969 lines, same provenance and checks; it extends the first file) adds: rank-two intervals have between 1 and 6 middle elements (6 occurs); squarefree n gives the set-partition lattice; the lattice classification (p^k for k ≤ 4, p²q, p²q² are lattices; divisibility by p^5, p³q or p²qr excludes all joins); the containment isomorphism preserves the interval Möbius function and the official function is μ(x, ⊤); strict sign alternation of the official function when n has a simple prime factor. A third round, `lean/FactorizationOrder3.lean` (4,150 lines, same provenance and checks; it extends the second file) adds: the lattice classification as a single equivalence (all binary joins ⟺ all binary meets ⟺ n squarefree or p², p³, p⁴, p²q, p²q²); the two-variable simple-prime Möbius recurrence; and the theorem that sign alternation of the Möbius function on all intervals (and on lower intervals) is inherited by divisors and unchanged by a simple prime factor. A fourth round, `lean/FactorizationOrder4.lean` (5,327 lines, extends the third file; written by Claude, recompiled by the coordinator on 2026-12-15) adds, via kernel-checked certificates: two explicit failures of Möbius sign alternation (an interval of rank 5 with value +1 in 2⁵·3⁴·5⁴·7², and a lower interval of rank 8 with value −2 in 2⁵·3⁵), a general formula for the Möbius value of rank-three intervals, the disconnected rank-three interval (two hexagons, value −1), and the failure of lower semimodularity at 36. A fifth round, `lean/FactorizationOrder5.lean` (14,003 lines; supersedes the fourth file, which as a whole needs more than 6 GB of memory, by replacing two proofs — it compiles with a peak of about 5.2 GB) and `lean/FactorizationOrder5_p16.lean` (self-contained), adds: failure of sign alternation for every n divisible by p^20, p^5q^5 or p^5q^4r^4s^2 and for upper intervals of p^22; sign alternation on all intervals for p^k with k ≤ 16 (also times a squarefree number prime to p); the characteristic polynomial of p^3q does not split over ℤ; all six rank-two interval widths occur. Sign alternation for p^17–p^19 is not formalized. A separate file `lean/RankNumbers.lean` (1,058 lines) starts the formalization of Paper 3: rank numbers, their identification with Stirling numbers (squarefree n) and with partitions into k parts (prime powers), the kernel identity for simple primes, W(p^4) not log-concave, and W_1W_3 ≤ W_2² for all n; `lean/RankNumbers2.lean` (1,913 lines, extends it) adds the preservation lemma of Paper 3, log-concavity of the Stirling rows, and log-concavity of the rank numbers of p^2·M, p^3·M (all squarefree M prime to p) and p^4·M (M ≠ 1); `lean/RankNumbers3.lean` (2,740 lines, extends both) adds interval support, the positivity part of Lemma 2.5, Theorem 4.1 (K_{qN} = K_N·K_(1)) and the two-colour case p^2·q^2·M; `lean/RankNumbers4.lean` (3,835 lines, extends all three; compile this one) adds Proposition 4.2, the top end of every row with its exact list of exceptions, and the kernel (5). `lean/RankNumbersMany.lean` (844 lines, self-contained) proves the many-colour theorem of Paper 3 (Theorem 7.1). `lean/RankNumbersEnds.lean` (892 lines, self-contained) adds strictness in Theorem 6.1, the exceptions of Theorem 6.4 and the one-colour case of Theorem 6.3(2). The remaining kernels, the rest of Theorems 6.3–6.4 and Corollary 6.5 of Paper 3 are not formalized. `lean/CMObstructions.lean` (648 lines) checks one combinatorial ingredient of Paper 1: the rank-3 interval used for the shape (9,2) has an open part consisting of two disjoint hexagons. `lean/CMObstructions2.lean` (1,590 lines, extends it) adds further combinatorial statements of Paper 1 (the counterexamples of Proposition 3.1, the interval sizes of Proposition 4.5, the equivalence of the two forms of the shape conditions in Theorems A and B, the table of Section 7); it does not define Cohen–Macaulayness or shellability, so the classification itself is not machine-checked. `lean/HallTheorem.lean` (257 lines, Mathlib only) formalizes Philip Hall's theorem (the Möbius function is the alternating count of chains, i.e. the reduced Euler characteristic of the order complex of the open interval, defined combinatorially); `lean/FactorizationHall.lean` (1,818 lines, self-contained) connects it to the factorization orders: their Möbius function is the reduced Euler characteristic of the order complex of the open interval, sign alternation is restated in those terms, and the (9,2) interval of Paper 1 has reduced Euler characteristic −1. `lean/FactorizationHall2p20.lean` does the same for the 2^20 witness (reduced Euler characteristic −2), and `lean/CMObstructions3.lean` adds the Möbius form of Proposition 4.4 of Paper 1 (|μ(0̂,1̂)| = (n−1)!/∏λ_i! when there is a simple colour) and Lemma 4.2. Homology, Cohen–Macaulayness and shellability remain unformalized. The Cohen–Macaulay and shellability classifications, and the remaining finite parts of the Möbius-sign classification, are **not** formalized.

## Prior work

- M. Mirzavaziri and D. Yaqubi, arXiv:2611.18194 (v1, 13 Nov 2026). They determine μ when n has a simple prime
  factor q, with a(n) = 2H(n/q) there (H = number of ordered factorizations), and their Theorem 6 gives the Möbius
  function of pointed multiset-partition posets. Nothing is proved there for prime powers. Their Conjecture 8: μ
  at the prime factorization is 0 or has sign (−1)^{Ω(n)+1}. Its sign clause is false (Negative results 3;
  `proofs/results_2026-12-11a.md` §0).
- the-omega-institute/trureturing, issue #31640 (opened 2026-11-19): a preregistered refutation of the sign clause
  of Conjecture 8 at n = 2^7·3^7 (value +344). It is earlier than our counterexample.
- P. Hersh and R. Kleinberg, "A multiplicative deformation of the Möbius function for the poset of partitions of
  a multiset", Contemporary Mathematics 479 (2009). They note that the ordinary Möbius function of these posets is
  badly behaved and study a multiplicative deformation μ′; their Theorem 3.1 gives the value that also appears in
  our generic-core theorem.
- E. Babson and P. Hersh, "Discrete Morse functions from lexicographic orders", Trans. Amer. Math. Soc. 357
  (2005), arXiv:math/0311265; the lexicographic Morse route below uses their framework. Their Proposition 5.1
  (hook shapes λ = (m, 1^k): μ = 0 iff m > 3k) appears to contain the vanishing μ(1^k, (k)) = 0. Krstic (below)
  reports an "apparent discrepancy": (4,1), (5,1), (6,1) and (7,1,1) satisfy the hypothesis of Proposition 5.1 but
  have μ ≠ 0; the preprint leaves open whether this bears on the proof of their Theorem 5.1. The published values
  ν(a,1) = (−1)^a here are nonzero, as Krstic states; the paraphrase above was not rechecked against the paper. The
  direct proof of the vanishing in `proofs/basic.md` §0 does not use Proposition 5.1. (Update 2026-12-12: the text,
  p.23, reads "μ_P(0̂,1̂) = 0 if and only if λ_1 > 3(l(λ)−1)", which for λ = (m, 1^k) is m > 3k, so the paraphrase is
  accurate. Read for k = 0 it gives the vanishing μ(1^n, (n)) = 0 for n ≥ 3, which is correct. For k ≥ 1 the "iff"
  fails: besides Krstic's computations, V̄_(a,1) ≃ S^(a−2) (ANS-133 §B, refereed ACCEPT in ANS-136) gives
  μ = (−1)^a ≠ 0 for every a ≥ 2 with a proof; `proofs/results_2026-12-12b.md` §4.)
  Their Question 1.1 (p.6) asks whether the poset of partitions of a multiset (their quotient poset Π_n/S_λ,
  pp.12–13; for λ = (a,b) our V_(a,b)) is always homotopy equivalent to a wedge of spheres of top dimension; they
  answer it affirmatively for hook shapes (§5, Theorem 5.1). Krstic (below) answered it first, in the negative, for
  (4,4) and (5,4); the certificates in `proofs/results_2026-12-11e.md` are later, independent confirmations. The
  puzzle of their Section 5.8 is not treated here.
- S. Donau, arXiv:1202.4368 and arXiv:1204.2693, and G. Arone and L. Brantner, arXiv:1801.01491, study quotient
  complexes Δ(Π̄_n)/G and quotient spaces of the partition complex, a different object from the orbit poset Π_n/S_λ
  (abstracts only read). Hersh–Kleinberg, Contemp. Math. 479 (preprint version), contains no answer to Question 1.1
  (`reviews/ANS-143-claude-literature-check.md` §1; the answer is Krstic's, below). Kozlov's book, the full text
  of Ziegler 1986 and Sundaram were not checked.
- A. Krstic, "The Poset of Partitions of a Multiset Is Not Always a Wedge of Top-Dimensional Spheres", preprint,
  Zenodo, 29 November 2026, DOI 10.5281/zenodo.24662811 (version 1.0.0: 10.5281/zenodo.24662812), CC BY 4.0.
  Theorem 1 answers Babson–Hersh Question 1.1 in the negative: (a) λ = (4,4), an element of order 2 in H̃_4;
  (b) λ = (5,4), a direct summand ℤ in H̃_5; (c) λ = (7,6), μ = −57. (a) and (b) come with integral chain/cochain
  certificates ((a) is also formalized in Lean 4). The preprint also reports homology for 254 shapes (computational),
  a computational check that the known counterexample to the Mirzavaziri–Yaqubi sign conjecture is minimal, and an
  apparent discrepancy with Babson–Hersh Proposition 5.1. Agreement with this repository: (4,4) H̃_4 = ℤ/2,
  H̃_5 = ℤ^8; (5,4) H̃_5 = ℤ, H̃_6 = ℤ^14; (7,6) β_9 = 189, β_10 = 132; and in the 41 pairs of
  `data/nu_betti_table.csv`, β_(d−1) = 0 for b ≤ 3 and β_(d−1) > 0 for b ≥ 4 except (4,4), as the preprint reports.
  Read from its LaTeX source (`reviews/ANS-143-claude-literature-check.md`, not refereed).
  Its data file `betti.json` (254 shapes, several primes) agrees with all 41 two-colour pairs computed here and
  refutes top-two concentration from (8,6) on (`reviews/ANS-145-claude-krstic-comparison.md`, not refereed). Its
  Table 1 tabulates the signs of μ for two colours with a+b ≤ 17. Its Conjecture 4 (a closed form for (a,2), stated
  without proof) follows for all a from the b = 2 strip of ANS-120 Theorem 3 (`proofs/results_2026-12-12b.md` §3). Not found in
  the preprint (within what ANS-145 read): Δ(S̄) ≃ Δ(V̄), V̄_(a,1) ≃ S^(a−2) as a statement, and the growth of
  β_d, β_(d−1).
  Its final Question (§4), whether Δ_λ is a wedge of spheres of dimension n−3 for all λ = (a,2) and (a,3), is
  answered for λ = (a,2) by Theorem A (`proofs/results_2026-12-12d.md`; refereed internally by two independent models,
  not peer-reviewed); λ = (a,3) remains open (of the three lemmas of the reduction, Lemma 1 is now proved, by hand
  (`proofs/results_2026-12-12f.md`) and independently by computer (`proofs/results_2026-12-12e.md`)).
- G. M. Ziegler, "On the poset of partitions of an integer", J. Combin. Theory Ser. A 42 (1986), 215–222: the
  poset of partitions of n under refinement is not Cohen–Macaulay for n ≥ 19, and its Möbius function does not
  alternate in sign in general. (We have not read the paper itself, only its abstract as reported and citations of
  it; a secondary source gives n ≥ 111 for the non-alternation.) So the failure of sign alternation is Ziegler's;
  our counterexamples below are smaller explicit instances.
- The Left to Solve statement `oeis-a369713` with the merged reductions R1 (#142845) and R2 (#152491) in
  lefttosolve2/open-math-agents. Our review report on R2: lefttosolve2/open-math-agents#192761.

## Results

Status: **paper proof** = written proof by an AI instance, read line by line by a second AI instance, not
machine-checked, not refereed by a human; **paper proof (single reading)** = written by one AI instance and not
independently re-read; **paper proof (Codex; refereed by Codex, separate run)** = a written Codex argument with a separate Codex referee report;
**paper proof (Codex; not refereed)** = a written Codex argument without a referee report;
**machine-checked (Lean)** refers only to the items listed above. The fourth-row identity, growth, and signs
carry the explicit ANS-101 qualification that the degree-108 certificate was not independently reproduced;
**numerical** = exact computation only; **conjecture** = supported by
exact data in the stated range. Notation (𝒩, ≤*, μ_𝒩, the A-trick) is fixed in `proofs/upper_bounds.md` §0–§1.

| statement | where | status |
|---|---|---|
| Sign clause of Mirzavaziri–Yaqubi Conjecture 8 fails: ν(7,6)=ν(6,7)=−57<0 at n=p^7q^6, Ω=13 (smallest integer 93,312); the only violation among a,b≥2, a+b≤13; also fails at p^kq^k for 7≤k≤20 and p^(k+1)q^k for 6≤k≤19; all 15 two-prime values of the paper's Table 1 agree | `proofs/results_2026-12-11a.md` §0; `proofs/results_2026-12-11b.md` §0; `data/nu_sign_check.py`; `data/nu_table.csv`; `negative_results.md` §3 | numerical, exact; −57 by five independent computations; values outside 17×17 by one algorithm; infinitely many failures conjectural; minimality in Ω open in this repository's computations; first public refutation: trureturing #31640; Krstic 2026 (Zenodo) Theorem 1(c) gives the same value and reports a computational minimality check (not examined here; `proofs/results_2026-12-12a.md` §2); the signs for a+b≤17 were tabulated earlier in Krstic 2026 Table 1 |
| Source support: adding an absent block z∈{(2,0),(1,1),(0,2)} negates the lower weight w, two copies give 0, a pure block of size ≥3 gives 0; only mixed cores of size ≥3 remain | `proofs/results_2026-12-11a.md` §1; `reviews/ANS-120-codex-source-recurrence.md` Theorems 1–2, (5); referee `reviews/ANS-123-claude-referee-of-ANS-120.md` | paper proof (Codex, blind; refereed by Claude, separate instance (ANS-123): no error found) |
| Signed core generating function (1+x+y)/((1+x)(1+y)(1−xy)); fibre sums 1_(a=b)−(−1)^(a+b)min(a,b); exact formula for ν(a,b) by multi-block cores; ν(a,1)=(−1)^a | `proofs/results_2026-12-11a.md` §1; `reviews/ANS-120-codex-source-recurrence.md` (6)–(10); referee `reviews/ANS-123-claude-referee-of-ANS-120.md` | paper proof (Codex, blind; refereed by Claude, separate instance (ANS-123): no error found); a signed identity, not an absolute bound |
| Two height-one blocks: w({(i,1),(i,1)})=F_(i−1), w({(i,1),(j,1)})=(−1)^(i+j)F_(i+1) for i<j; b=2 strip Σν(a,2)x^a=(−1+x²+x³)/((1+x)(1−x²−x⁴)), rate √φ (blind re-derivation of the known p^a q² bottom formulas; Krstic's Conjecture 4, a closed form for (a,2) stated without proof, follows from this series for all a, `proofs/results_2026-12-12b.md` §3) | `proofs/results_2026-12-11a.md` §1; `reviews/ANS-120-codex-source-recurrence.md` Theorem 3, (16)–(18); referee `reviews/ANS-123-claude-referee-of-ANS-120.md` | paper proof (Codex, blind; refereed by Claude, separate instance (ANS-123): no error found) |
| **Theorem A:** for every a≥2, Δ(V̄_(a,2)) ≃ a wedge of \|ν(a,2)\| spheres S^(a−1); V̄_(a,2) ≃ ⋁_i Σ L(i,a−i) over the coatoms C_i={(i,1),(a−i,1)}, L(i,j) ≃ ⋁_(F_i) S^(i+j−2) (i<j), L(i,i) ≃ ⋁_(F_(i−2)) S^(2i−2) (F_0=F_1=1); reproves Krstic's Conjecture 4 with sign; answers Krstic's final Question for λ=(a,2) (to our knowledge, within the search of ANS-152 Part A) | `proofs/results_2026-12-12d.md` §§0–1; `reviews/ANS-150-claude-strip-homotopy-type.md` §A; referees `reviews/ANS-152-claude-referee-ANS-150.md` Part B, `reviews/ANS-159-codex-referee-theorem-A.md` | paper proof (Claude); refereed internally by two independent models (Claude instance: ACCEPT; Codex: MINOR, repairs applied); not peer-reviewed; no human has checked it (ANS-152 three editorial points, ANS-159 repairs listed as errata in `proofs/results_2026-12-12d.md` §5); numerically confirmed for a≤12 (referee, in V) and a≤15 (integral Morse matching, ANS-151, computer-assisted (exact; not independently re-run)) |
| b=3: Δ(V̄_(a,3)) is a wedge of \|ν(a,3)\| spheres S^a if three lemmas hold (top-degree homology of the lower intervals below {(p,1),(q,1),(r,1)} and {(a−l,2),(l,1)}, and surjectivity over ℤ of a boundary map between them); exact sequence of the triple (V̄, A∪B3, A); Lemma 1 is proved (computer-assisted), Lemmas 2 and 3 are **not proved** (Krstic's question for λ=(a,3) open) | `proofs/results_2026-12-12d.md` §3; `reviews/ANS-150-claude-strip-homotopy-type.md` §B; referee `reviews/ANS-152-claude-referee-ANS-150.md` Parts C–E; data `reviews/ANS-151-claude-strip-data.md` §§1–2 | reduction: paper proof (Claude; refereed by Claude, separate instance (ANS-152): ACCEPT); Lemma 1: computer-assisted proof; refereed internally by two independent models; not peer-reviewed (row below); Lemmas 2 and 3: **not proved**; wedge for a≤10 computer-assisted (exact; not independently re-run) (a=9, 10 only through ANS-151), not independently refereed; a local triangular-cover proof of Lemma 3 fails over ℤ at a=9 (torsion in the pieces) |
| b=3, Lemma 1: for every a and every z={(p,1),(q,1),(r,1)}, the lower interval L(z)=(0̂,z) is a wedge of β(p,q,r) spheres S^(a−2) (a point if two of p,q,r equal 1); explicit recursions: p=0 is Theorem A, L(1,q,r) ≃ Σ L(q,r), L(p,q,r) ≃ Σ L(p,q,r−1) for r≥q+2, and seven boundary rows for p≥2, r≤q+1 (coatom sets with contractible complement); an explicit ℤ-basis of H̃_(a−2) indexed by labelled reduction paths ending in monomer–dimer tilings. Independently: H̃(L(z)) free and concentrated in degree a−2 by a homology-level prover (four sound rules) plus an induction over κ4 types with an all-D base check for 14≤a≤32 (76146 pairs, three independent programs); direct run a≤120 | `proofs/results_2026-12-12f.md` §§2–6; `reviews/ANS-161-codex-b3-round2.md` §§1–5; referee `reviews/ANS-163-claude-referee-ANS-161.md`; recursions found in `reviews/ANS-155-claude-b3-structure.md` §1; computer-assisted proof `proofs/results_2026-12-12e.md` §1, `reviews/ANS-154-claude-b3-lemmas.md` §§1–4, referees `reviews/ANS-156-claude-referee-ANS-154.md`, `reviews/ANS-160-codex-referee-b3-lemma1.md`, programs `compute/b3_lemma1/` | by hand: paper proof (Codex); refereed internally by a separate Claude instance (ACCEPT, one minor table correction); not peer-reviewed; no human has checked it (erratum in `proofs/results_2026-12-12f.md` §5); inputs Theorem A, ANS-154 §3, support-model equivalence (all refereed); no code in the trust base; recursions first found numerically in ANS-155 (not refereed). By computer: computer-assisted proof; refereed internally by two independent models; not peer-reviewed (Claude instance: ACCEPT; Codex: §3 MINOR, corrections in `proofs/results_2026-12-12e.md` §1.0, prover and induction ACCEPT); trust: `l3tc.py` and the model of the lower intervals. The two proofs are independent and agree (sphere counts = prover ranks for all 2240 admissible triples with a≤40, ANS-163) |
| b=3, Lemma 2 (partial): H̃(L(y_l)) for y_l={(a−l,2),(l,1)} concentrated in degree a−1; by hand (ANS-162 §2): Q_(k,1) ≃ Σ V̄_(k,2), and Q_(k,l) ≃ Σ Q_(k,l−1) for l≥k, (k,l)≠(3,3), Q_(3,3) ≃ ⋁_4 S^5, where Q_(k,l)=L({(k,2),(l,1)}), so the open region is 2≤l<k; computer-assisted for k≤7 and all l (ANS-166); certified for a≤7 and for 153 of 273 instances with a≤22; exact obstruction: links with H̃ one below the top (e.g. L(2,3,3)∖{(2,2,3),(1,3,3)}); finite certificates Q_(k,2)=L({(k,2),(2,1)}) ≃ Σ Q_(k−1,2) ∨ Σ L(2,k) for 3≤k≤6 (Q_(6,2) ≃ ⋁_9 S^7), the same pattern failing at k=7; numerical regimes: L(y_(a,1)) ≃ Σ V̄_(a−1,2) and L(y_(a,l)) ≃ Σ L(y_(a−1,l−1)) for l≥a−l except (a,l)=(6,3) (coatom collapses for a≤8, Betti numbers for a≤10), no one-step coatom decomposition of V̄_(6,3); Lemmas 2 and 3 both come down to surjectivity over ℤ between top homologies | `proofs/results_2026-12-12g.md` §§1, 3–4; `reviews/ANS-162-codex-b3-round3.md` §2; referee `reviews/ANS-167-codex-referee-round3-and-119.md`; `reviews/ANS-166-codex-b3-round4.md` §3.4; `reviews/ANS-165-claude-b3-lemma2-coatoms.md`; `proofs/results_2026-12-12e.md` §2; `reviews/ANS-154-claude-b3-lemmas.md` §5; `proofs/results_2026-12-12f.md` §7; `reviews/ANS-161-codex-b3-round2.md` §6; `reviews/ANS-155-claude-b3-structure.md` §§2–3 | **not proved** in general (open for 2≤l<k, k≥8); l=0, l=a proved (ANS-150 §B.2); l=1 and l≥k: paper proof (Codex), refereed by Codex in a separate session (ANS-167, ACCEPT), the l≥k regime relative to unrefereed round-1 inputs (Q_(k,l), k≤2, and Q_(3,2)); k≤7: computer-assisted, unrefereed (programs not included); ANS-165 coatom certificates a≤10: computer-assisted, unrefereed; certified cases computer-assisted, unrefereed (programs not included); Q_(k,2), 3≤k≤6: finite certificates, unrefereed (ANS-161 §6; programs not included); ANS-155 regimes: NUMERICAL, unrefereed |
| b=3, Lemma 3 (partial): the reduced boundary map ∂_(≥2) is onto over ℤ for a≤13 (matrices up to 112×284); largest-coordinate residue lemma: H̃(L(p,q,r+1)) → H̃(L(p,q,r)) onto over ℤ for every triple; the blocks for triples with minimum 0 or 1 are onto for all a; a stabilization theorem for largest-coordinate blocks; H̃_10(V̄_(11,3))=H̃_11(V̄_(12,3))=0 over ℤ; the unitriangular-minor pattern of round 3 fails at a=13 in its bases | `proofs/results_2026-12-12g.md` §§1–4; `reviews/ANS-162-codex-b3-round3.md` §§3–8; `reviews/ANS-166-codex-b3-round4.md`; `reviews/ANS-155-claude-b3-structure.md` §3.2 | residue lemma: paper proof (Codex), refereed by Codex in a separate session (ANS-167, ACCEPT); everything else unrefereed: blocks p≤1 and stabilization are paper proofs (Codex), the a≤13 surjectivity and the rest exact computations (programs not included); Lemma 3 for general a **not proved** |
| Intervals of V itself: many intervals (u,v) of V_(a,b) are not top-concentrated, over F_2 from (8,2) and (8,3), over F_p (p=1000003) from (9,2); for (9,2), u={(2,0),(2,0),(1,1),(0,1)} plus red singletons, v=1̂: H̃_4=ℤ^3, H̃_5=ℤ^112 below the top degree 5, so V_(9,2) is not Cohen–Macaulay over ℚ; V_(8,2), V_(8,3) not Cohen–Macaulay over F_2; no lower interval affected | `proofs/results_2026-12-12d.md` §4; `reviews/ANS-151-claude-strip-data.md` §3 | the (9,2) interval over ℤ: computer-assisted (exact; not independently re-run); the other intervals NUMERICAL (finite fields); programs not part of this repository; data report refereed internally in ANS-156 (ACCEPT; Part 2 and its last paragraph) |
| Exact core recurrence w(P)=−Σ_(Q≺P) c(P,Q)w(Q) over mixed cores, with c∈{−2,−1,0,1} | `proofs/results_2026-12-11a.md` §1; `reviews/ANS-120-codex-source-recurrence.md` Theorem 4; referee `reviews/ANS-123-claude-referee-of-ANS-120.md` | paper proof (Codex, blind; refereed by Claude, separate instance (ANS-123): no error found); implementation identities (22)–(23) checked only by agreement of programs; GAP (ANS-122): the one-block check by (8) at ANS-120 line 541 is automatic and tests nothing, the values themselves are correct |
| Orbit-space Euler characteristic E(a,b) has an explicit Lie-character formula; ν−E is an alternating sum of chain-lifting surpluses; E(5,2)=3≠4=ν(5,2) | `proofs/results_2026-12-11a.md` §1; `reviews/ANS-120-codex-source-recurrence.md` (25)–(26) | paper proof (Codex, blind; refereed by Claude, separate instance (ANS-123): no error found) |
| ν(k,k) for k≤20 (ν(20,20)=65,196,773,447,548), near-diagonal values, antidiagonal maxima (complete for a+b≤36), rows b≤16; the finite observation \|ν(a,b)\|≤2^(a+b) fails from a+b=27 (\|ν(13,14)\|=150,098,316>2^27; ν(15,15)>2^30); hence A≥\|ν(20,20)\|^(1/40)=2.2149… | `proofs/results_2026-12-11b.md` §3; `proofs/results_2026-12-11a.md` §2; `reviews/ANS-122-claude-nu-data.md`; `reviews/ANS-120-codex-source-recurrence.md` §8; `data/nu_diagonal.csv`, `data/nu_antidiagonal_max.csv`, `data/nu_rows_summary.csv`, `data/nu_table.csv` | numerical, exact; k≤15 by ANS-120 and an independent implementation (ANS-122); all points of 17×17, including ν(16,16) and ν(17,17), also by a second program of different lineage (ANS-122 addendum §B); k=18–20 by one algorithm only |
| Growth of \|ν\| in the data range (diagonal k≤20, antidiagonals a+b≤36): consistent with exponential growth, about 2.8 per unit of a+b, with an oscillating local ratio; slowly superexponential growth is not excluded. ANS-123's earlier guess of 3.2–3.3 (its line 93) is withdrawn by its author in ANS-125 §2.4 | `proofs/results_2026-12-11b.md` §§2–3; `proofs/results_2026-12-11a.md` §2; `reviews/ANS-122-claude-nu-data.md` §0 and addendum §A | heuristic from about two oscillation periods; no bound is proved |
| Every fixed row of ν: \|ν(a,b)\|≤D_b(R)R^a for every R>3, hence limsup_a \|ν(a,b)\|^(1/a)≤3 for each fixed b; proof by the isomorphism (i,t)↦i+Mt onto a scalar upper interval and ANS-102 (10) | `proofs/results_2026-12-11b.md` §1; draft `reviews/ANS-119-codex-rows-draft.md` §4 (R5); referee `reviews/ANS-125-claude-rows-and-amplitude.md` | paper proof (unfinished Codex draft; refereed by Claude (ANS-125), whose referee had read the draft beforehand, so not blind); sharpened to Γ_b≤3^(1−1/b) in the completed ANS-119 (row below); the amplitude D_b(R) is factorial in b |
| Row transfer of ν: recurrence R1, mixed-triple formula R2, operator expression R3, homogeneous inverse with 0≤N≤3^h | `proofs/results_2026-12-11b.md` §1; `reviews/ANS-119-codex-rows-draft.md` §§1–4; referee `reviews/ANS-125-claude-rows-and-amplitude.md` | paper proof (unfinished Codex draft; refereed by Claude (ANS-125), not blind) |
| Γ_b≤3^(1−1/b), so limsup_a \|ν(a,b)\|^(1/a)≤Γ_b<3 for each fixed b≥1; polyhedral proof that every fixed row is rational; row functions for b≤4 and exact rates 1, √φ=1.2720…, 1.4758…, 1.6310… for b=1–4 | `proofs/results_2026-12-12g.md` §5; completed report `reviews/ANS-119-codex-rows.md`; referee `reviews/ANS-167-codex-referee-round3-and-119.md` Document 2; earlier draft `reviews/ANS-119-codex-rows-draft.md` §§3–4 and `reviews/ANS-125-claude-rows-and-amplitude.md` Part 1 | paper proof (Codex; completed ANS-119); refereed by Codex in a separate session (ANS-167: ACCEPT, no errors, two editorial clarifications), not by an independent model; not peer-reviewed. This closes, for these statements, the GAP that ANS-125 found in the unfinished draft. Numerically ρ(T_c)^(1/c)<3^(1−1/c) for c≤15 (`data/gamma_rows.csv`) |
| Amplitude: by ν(a,b)=ν(b,a), a bound sup_a \|ν(a,b)\|Γ^(−a)≤B^b is equivalent to \|ν(a,b)\|≤A^(a+b); state-level positive majorants grow like merge-chain counts 1, 2, 6, 18, 74, … (at a=0) and cannot give B^b | `proofs/results_2026-12-11b.md` §2; `reviews/ANS-125-claude-rows-and-amplitude.md` Part 2 | equivalence: paper proof (elementary); majorant failure: numerical; sufficient statements (P1), (P3) open |
| Homology of the open interval (0̂,1̂) of V_(a,b): χ̃=ν; reduced homology only in the top two dimensions d=a+b−3 and d−1 (in this range; **correction 2026-12-12:** false in general, refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed) from (8,6) on, `negative_results.md` §21); β_d=\|ν\| for b≤3; H̃_(d−1)≠0 for b≥4 and a≥5 (β_(d−1), β_d = 7, 25 at (5,5) and 19, 42 at (6,5)); torsion only 2-torsion at (4,4) (p=2,3 tested); best acyclic matchings found have 1–3.33 times Σβ critical cells | `proofs/results_2026-12-11c.md` §1; `reviews/ANS-127-claude-homology-morse.md`; `data/nu_homology_table.csv` | numerical (34 pairs a≥b: a+b≤13 for b≤2, ≤12 for b=3, ≤11 for b≥4); **not refereed**; all 34 rows agree with Krstic's independent computation (ANS-145) |
| The open intervals of V_(a,b) and of the support subposet S_(a,b) reduce to the same beat core, hence are homotopy equivalent | `proofs/results_2026-12-11c.md` §1; `reviews/ANS-127-claude-homology-morse.md` §1; `data/nu_support_sizes.csv` | numerical for all 29 pairs with a+b≤11; proved for all a,b in `reviews/ANS-133-claude-betti-generators.md` §A (Quillen fibre lemma); **not refereed** |
| The diagonal sign change (ν(6,6)=−4, ν(7,7)=344) is β_(d−1) overtaking β_d (a description of a+b≤13: from (8,6) on three or more dimensions contribute, by Krstic's data (numerical, not reproduced here; ANS-145, not refereed)) | `proofs/results_2026-12-11c.md` §1; `reviews/ANS-127-claude-homology-morse.md` conclusion 2 and addendum | conjecture; numerically ν(6,6)=β_8−β_9=71−75 and β_(d−1)/β_d=0.28, 0.45, 0.95, 1.43 at (5,5), (6,5), (6,6), (7,6) (the last with β_9 derived from χ); **not refereed**; the signs for a+b≤17 were tabulated earlier in Krstic 2026 Table 1 |
| Two cancellation routes closed: the Theorem-1 involution does not extend to repeated mixed blocks (w({(2,1),(2,1)})=1); the complementation identity ν=Σ_λ μ(0̂,y_λ)μ(y_λ,1̂) fails, first at (3,2) (ν=2, sum 1), and V_(3,2) is not a lattice. Lemmas: w((2,1)^m)=1; c(P,Q)=0 on cones; (P1) of ANS-125 is the target at one inverse level (**correction 2026-12-12:** (P1) implies the target; the converse needs the target for all upper intervals with b tags (constant (1+1/Γ)B), not only for ν (ANS-147, not refereed)) | `proofs/results_2026-12-11c.md` §2; `reviews/ANS-128-claude-signed-cancellation.md` | counterexamples: numerical, exact; L1–L3: paper proof (Claude); **not refereed**; L1, L2, the complements, the Björner–Walker failure and the values re-verified (ACCEPT) in ANS-147 **by the same author, not an independent referee** (ANS-147 not refereed); correction: the L2 illustration in ANS-128 lines 34–35 is wrong (c = 0 there, a cone), L2 itself unaffected |
| Blind rediscovery of ANS-120 Theorems 3–4 and (7)–(9) (given Theorems 1–2 as rules): big-mixed core recurrence, single-block fibre sums, two height-one blocks; row-b denominators contain a degree-b polynomial in t=x^b (b=2: t²+t−1, b=3: t³+t²−3t−1); \|ν(a,b)\|≤3^(a+b) for a+b≤24 | `proofs/results_2026-12-11c.md` §3; `reviews/ANS-129-claude-blind.md` | independent confirmation of known results, not new; paper proof (Claude, blind); **not refereed**; denominators for b≥4 and \|ν\|≤3^(a+b) in general: conjecture; "degree b" fails at b=4 for the equal-parts thin family (degree 7; ANS-130, not refereed) |
| Betti numbers β_d, β_(d−1) of Δ((0̂,1̂)) in V_(a,b) to a+b=13 and (10,4): all dimensions at (8,4), (7,5), (6,6) (H̃ only in d, d−1; ν(6,6)=71−75); 2-torsion only, in H_(d−1)(Z) (both only in this range: Krstic's data (numerical, not reproduced here; ANS-145, not refereed) have homology below d−1 from (8,6) on and 3-torsion); β_(d−1)=a−4 on row 4 breaks at a=9 | `proofs/results_2026-12-11d.md` §1; `reviews/ANS-127-claude-homology-morse.md` addendum; `data/nu_betti_table.csv` | numerical; all dimensions of (6,6) and (8,4) confirmed by a second, separate run (ANS-127 recheck); (7,5) all dimensions, (7,6), (10,4) and β_9 of (9,4) not rerun; β_d at (8,5), (7,6), (10,4) by a probabilistic method and β_(d−1) there from χ assuming vanishing below d−1; **not refereed**; all 41 rows (both Betti numbers, mod 2, ν) agree with Krstic's independent computation (ANS-145), including the χ-derived β_(d−1) and the rows not rerun |
| Δ(S̄_(a,b)) ≃ Δ(V̄_(a,b)) for all a,b; V̄_(a,1) ≃ S^(a−2) (ordinal sum of a−1 two-element antichains); explicit generator of the first rational H̃_(d−1) at (5,4) from a 22-element 4-pseudomanifold below the coatom {(3,2),(2,2)} | `proofs/results_2026-12-11d.md` §2; `reviews/ANS-133-claude-betti-generators.md` §§A–C | paper proof (Claude) for §§A–B, refereed by a separate Claude instance in ANS-136 (ACCEPT; Q+z to be read as merging two singletons into z; ANS-136 itself not refereed); generator: numerical; coatom conjecture of §F: conjecture; §§C–F **not refereed** |
| Independent confirmation of Krstic 2026 Theorem 1(a),(b) (Zenodo, DOI 10.5281/zenodo.24662811), which answered Babson–Hersh Question 1.1 in the negative for λ=(4,4) and (5,4): H̃_4(Δ(V̄_(4,4));ℤ)⊇ℤ/2 (no wedge of spheres of any dimensions); H̃_5(Δ(V̄_(5,4));ℚ)≠0 with top dimension 6 (no wedge of top-dimensional spheres) | `proofs/results_2026-12-11e.md`; `proofs/results_2026-12-12a.md` §1; `reviews/ANS-137-claude-integral-certificate.md`; `data/cert_4_4_torsion.json`, `data/cert_5_4_rational.json`; `compute/multiset_partition_homology.py` | independent confirmation of Krstic 2026 Theorem 1 (a)(b); not new; the two classes: computer-checked certificates (cycle, witness and cocycle checked by the script; simplices checked to lie in the complex); full values ℤ/2, ℤ^8 and ℤ, ℤ^14: numerical (Smith form; agree with two mod p computations); values already in ANS-110/ANS-127; **not refereed** |
| Comparison with Krstic's data file (betti.json, 254 shapes): 0 disagreements with our 41 two-colour pairs (both Betti numbers, mod 2, ν; including χ-derived β_(d−1)=72, 189, 22); top-two concentration fails from (8,6) (H̃_9≠0, d=11), holds for two colours with a+b≤13 and for (7,7), (9,5), (10,4); torsion also at d−2, d−3, d−4 and at the prime 3; Krstic's Conjecture 4 ((a,2) closed form) follows from the b=2 strip of ANS-120 Thm 3 | `proofs/results_2026-12-12b.md`; `reviews/ANS-145-claude-krstic-comparison.md`; `negative_results.md` §21 | Krstic's values: numerical, read only, not reproduced here (no code from the record run); comparison: numerical; Conjecture 4 implication: paper proof (rational series of bounded degree), coefficients checked for a≤399; **not refereed** |
| The Björner–Wachs–Welker fibre theorem does not apply directly to Π̄_n→V̄_(a,b) in either orientation ((5,2): 3<4); attachment Lemmas 1–2; rational reformulation H̃_i(V̄;Q)≅H_(i−1)(K) for i≤d−1; Conjecture G: H̃_i(W̄(v))=0 for i<\|v\|−4 | `proofs/results_2026-12-11d.md` §3; `reviews/ANS-132-claude-fibre-connectivity.md`; referee `reviews/ANS-135-claude-top-betti-bound.md` §A | Lemmas 1–2 and Props. 1, 3: paper proof (Claude), refereed by a separate Claude instance in ANS-135 (ACCEPT; ANS-135 itself not refereed); numerical claims and Conjecture G (708 upper intervals with a+b≤9, 2,804 one-colour multisets with n≤22): **not refereed**. **Correction: Conjecture G is false for upper intervals** (numerically refuted in ANS-139, not refereed: counterexamples W̄(v) for v={(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} in V_(10,5), H̃_3=30 in dimension 5, and the one-colour W̄(8,7,4,3,3,2,2,1), H̃_3=6; concentration for the full V̄_(a,b) is not refuted by ANS-139 and holds for all intervals with a+b≤10; it is refuted by Krstic's data (numerical, not reproduced here; ANS-145, not refereed) at (8,6)) |
| **Conjecture G is false for upper intervals**: W̄(v) for v={(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} (in V_(10,5)) has H̃_3=30, H̃_4=11, H̃_5=1260 (dimension 5); the one-colour W̄(8,7,4,3,3,2,2,1) has H̃_3=6; each contains a rank-4 interval S²⊔S². All intervals of V_(a,b) with a+b≤10 are top two (depth≥dim; the whole V̄_(8,6) is not, by Krstic's data (numerical, not reproduced here; ANS-145, not refereed)); depth≥dim fails from mass 15. Coatom induction reduces to the surjectivity (S_k), which no local condition implies | `proofs/results_2026-12-11f.md` §§0–1; `reviews/ANS-139-claude-coatom-induction.md` | counterexamples: numerical (three programs); S²⊔S² and the framework: paper proof (Claude); **not refereed**; proof parts (the S²⊔S² intervals; Lemma 1, Prop. 2, Lemma 3, depth and link criteria) refereed ACCEPT by a separate Claude instance in ANS-147 (not refereed itself); μ=−1279, −1092 reproduced there, the Betti numbers of the counterexamples not reproduced (they rest on the author's codes); depth≥dim is over GF(2), GF(3), GF(1000003) |
| Orbit model: [x^a y^b]PLog(1+x+y) = χ̃(Δ(Π̄_n)/G) = E(a,b) of ANS-120 (25), and ν−PL is the chain-lifting correction (26); m(x)=μ(0̂,x) is not a function of the ν-values of the blocks (m({(3,1),(2,1)})=−2, m({(3,1),(1,2)})=−1); the correction is not small; the target ⟺ exponential bound on ν−PL | `proofs/results_2026-12-11f.md` §2; `reviews/ANS-140-claude-two-block-system.md` | restates published results (ANS-120 (25)–(26); block multiplicativity failures of ANS-115, ANS-129 §4, ANS-135 §B.2) in plethystic form; paper proof (Claude) and numerical; **not refereed** |
| Chain-lifting correction of ANS-120 (26), D=ν−PL=Σ_c(−1)^(dim c)(1−r(c)): r(c) is not a product over levels but the number of isomorphism classes of levelled forests (level-i labels x_i, each label the sum of its children's); r(c)≥∏ step counts, strict for the one-colour chain {3,2}>{2,2,1}>{2,1,1,1} (r=2, steps 1·1); D=−Σ_j D_j with D_j=Σ_(r(c)>j)(−1)^(dim c), and D_j=0 for a+b≤8 except three entries | `proofs/results_2026-12-12a.md` §4; `reviews/ANS-142-claude-lifting-correction.md` | forest formula and inequality: paper proof (Claude); forest count = PL for a+b≤9 and (10,0), (9,1), (8,2), (7,3), D_j: numerical; ANS-120 (25)–(26) unchanged; **not refereed**; forest formula, inequality, strict example and the Burnside argument refereed ACCEPT by a separate Claude instance in ANS-148 (not refereed itself); the ANS-142 table lists D_1..D_8 only: for (7,3) the omitted tail Σ_(j≥9)D_j is −8, rows with a+b≤9 are complete |
| Thin blocks {(l_1,1),…,(l_b,1)}: exact one-dimensional recurrence; difference lemma in the number of parts 2; max \|M\|^(1/(a+b))≤1.392 in range, so the family does not determine the diagonal | `proofs/results_2026-12-11d.md` §4; `reviews/ANS-130-claude-two-top-degrees.md` §3 | recurrence and lemma: paper proof (Claude); size: numerical; polynomiality in z: conjecture; **not refereed**; §3.1 recurrence and §3.2 lemma refereed ACCEPT by a separate Claude instance in ANS-148 (not refereed itself; wording: "both fit" within the same matching) |
| Coatom inequality: β_top of a bounded graded poset ≤ Σ over coatoms c of β_top((0̂,c)); the product bound β_top((0̂,{u,v}))≤Kβ(u)β(v) fails, with unbounded ratio ({(1,i),(1,i)}: F_(i−1) against 1); the remaining sufficient statement (exponential bound on two-block lower intervals) is essentially the target | `proofs/results_2026-12-11d.md` §5; `reviews/ANS-135-claude-top-betti-bound.md` §B | inequality and unboundedness: paper proof (Claude); tightness: numerical (a+b≤9); **not refereed** |
| Walk core: valid endpoint-preserving sign-reversing involution, exact fixed-walk set, and x^d(1+1/(x−1)+x²)^h count for x>1 | `lean/A369713.lean`, `Walk.valid_walk_involution`, `Walk.mem_fixedWalks`, `Walk.fixed_walk_mass_count_bound` | machine-checked (Lean); does not formalize (W2) itself |
| Unit cancellation preserves lower Möbius values; terminal-core sum is (1−x)(1−y)(1+x+y); block multiplicativity fails at total size four | `proofs/results_2026-12-07a.md` §3; `reviews/ANS-115-codex-quotient-defects.md` §§2–3; referee `reviews/ANS-118-codex-referee-of-ANS-115.md` | paper proof (Codex; refereed by Codex, separate run) |
| Defects reduce to cores without 2 or 3; every lower fibre q>bottom is contractible if a≤3 or b≤2, hence m(a,b)=ν(a,b) for nonempty totals | `proofs/results_2026-12-07a.md` §3; `reviews/ANS-115-codex-quotient-defects.md` §5; referee `reviews/ANS-118-codex-referee-of-ANS-115.md` | paper proof (Codex; refereed by Codex, separate run) |
| Defect inclusion–exclusion over common-refinement ideals, and E≤exp(4(a+b)^(2/3))S_low; upper-link weights still matter | `proofs/results_2026-12-07a.md` §3; `reviews/ANS-115-codex-quotient-defects.md` §5; referee `reviews/ANS-118-codex-referee-of-ANS-115.md` | paper proof (Codex; refereed by Codex, separate run) |
| Source grid ν: 365 computed positive entries and 260 missing entries in the 25×25 square; source diagonals through 9 independently reproduced | `data/nu_source_table.csv`; `proofs/results_2026-12-07a.md` §4; `reviews/ANS-118-codex-referee-of-ANS-115.md`; `reviews/ANS-122-claude-nu-data.md` §4 | numerical; ANS-118 reviews ANS-115 with partial finite coverage, not the whole grid or full mass-60 sweep; ANS-122's independent core program agrees with 214 grid entries inside 15×15 |
| Matching polynomial depends on pivots; bad choices at (5,5) exceed 3^10, while uniformly good choices remain unproved | `proofs/results_2026-12-07a.md` §4; `reviews/ANS-115-codex-quotient-defects.md` §7; referee `reviews/ANS-118-codex-referee-of-ANS-115.md` | construction refereed; numerical: specific 59,962 polynomial not independently reproduced, a different valid 132,136 polynomial was reproduced |
| For every a,b≥5 the proper-part complex of [(2^a,3^b),(2a+3b)] is not Cohen–Macaulay and has no ordinary shelling, EL- or CL-labelling | `proofs/results_2026-12-07a.md` §5; `reviews/ANS-116-codex-nonshellable.md` §1; referee `reviews/ANS-117-codex-referee-of-ANS-116.md` | paper proof (Codex; refereed by Codex, separate run) |
| For positive r<s, saturated chains satisfy S_(q(q+1))(r,s)≥q!∏_(j=1)^(q−1)(j!)²; raw chain counts are superexponential | `proofs/results_2026-12-07a.md` §5; `reviews/ANS-116-codex-nonshellable.md` §2; referee `reviews/ANS-117-codex-referee-of-ANS-116.md` | paper proof (Codex; refereed by Codex, separate run); no superexponential Möbius claim |
| All 325 pairs with 0<2a+3b≤59 or a=b=12,…,17 satisfy the tested bound; m(17,17)=800,881,939,230 | `proofs/results_2026-12-07a.md` §5; `reviews/ANS-116-codex-nonshellable.md` §4; referee `reviews/ANS-117-codex-referee-of-ANS-116.md` | numerical; full declared domain independently recomputed, no asymptotic inference |
| Official main on integers with a simple prime factor: c=2; stronger a(qN)≤N² for prime q∤N, N>0 (Mirzavaziri–Yaqubi's case) | `lean/A369713.lean`, `main_simple_prime_factor`, `a_simple_prime_le_square`; `proofs/results_2026-12-06f.md` §1 | machine-checked (Lean) |
| Official main for every fixed exponent cap E: c=2(E+1); this is not one c uniform in E | `lean/A369713.lean`, `main_bounded_exponents_explicit`, `main_bounded_exponents` | machine-checked (Lean) |
| Distinct primes p,q: a(qp^k)=2^k for every k≥0; signed-word formula for every factorization | `lean/A369713.lean`, `a_simple_prime_column`, `follows_simple_prime_power_factorization` | machine-checked (Lean) |
| General two-size cancellation: Σ_(t=0)^min(a,b) μ(r^(a−t),s^(b−t),(r+s)^t)=0 for positive distinct r,s and a,b≥1 | `lean/A369713.lean`, `partition_two_size_cancellation`; `proofs/results_2026-12-07a.md` §1 | machine-checked (Lean) |
| Block-sum map is a surjective order map with lifting; point fibres are antichains and lower fibres are unions of cones | `proofs/results_2026-12-06f.md` §3; `reviews/ANS-110-codex-block-sum-quotient.md` §1 | paper proof (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Exact lower-fibre correction μ_P(bottom,top)=ν+Σ_q e_q μ_P(q,top); source and upper-link factors must be retained | `proofs/results_2026-12-06f.md` §4; `reviews/ANS-110-codex-block-sum-quotient.md` §2 | paper proof (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Total reduced Betti bound B_K(P̄)≤B_K(V̄)+Σ_q B_K(X_q)B_K((q,top)), for any field K | `proofs/results_2026-12-06f.md` §4; `reviews/ANS-110-codex-block-sum-quotient.md` Theorem 4 | paper proof (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Vector-poset size ≤exp(4(a+b)^(2/3)); uniformly for no-ones starting partitions of mass n, all lift sets have size ≤exp(o(n)); no chain-homology bound follows | `proofs/results_2026-12-06f.md` §5; `reviews/ANS-110-codex-block-sum-quotient.md` Theorems 5–6 | paper proof (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| First point-fibre collision at mass 14, (a,b)=(4,2), q=(6,8), with contractible lower fibre | `proofs/results_2026-12-06f.md` §6; `reviews/ANS-110-codex-block-sum-quotient.md` §4 | paper proof (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Quotient correction tested on all 120 positive pairs of mass ≤40; first nonzero Euler defects at mass 31 yield 50−2−1=47; sphere types S^7 and S^8 independently established in ANS-114 | `proofs/results_2026-12-06f.md` §6; `reviews/ANS-110-codex-block-sum-quotient.md` §§4,7 | numerical, exact (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Reduced Morse minima 10 at (4,4) and 15 at (5,4), exceeding absolute Möbius values 8 and 13; torsion already occurs in the vector (4,4) interval | `proofs/results_2026-12-06f.md` §6; `reviews/ANS-110-codex-block-sum-quotient.md` §§5,7 | numerical, exact (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)) |
| Acyclic matching-tree polynomial Φ has nonnegative coefficients and μ=−Φ(−1) for distinct endpoints; Φ(1)≤D^n would suffice but remains unproved | `proofs/results_2026-12-06f.md` §7; `reviews/ANS-110-codex-block-sum-quotient.md` §6 | paper proof of construction and implication (Codex; refereed by Codex, separate run (ANS-114); q>bottom for singleton-fibre contractibility; z≠(n) for μ=−Φ(−1)); exponential bound conjectural |
| Support lemma: μ(x, w) = 0 if w has no part 1 and ≥ ℓ₂(x) + 2 parts | `proofs/upper_bounds.md` §1 (Lemma 1) | paper proof |
| Lemma 2: for w without parts ≤ 2, μ_𝒩(ν, w) ≠ 0 only if ℓ(w) ≤ ℓ(ν) | `proofs/upper_bounds.md` §1 | paper proof |
| +1-layer recursion (ℓ(w) = ℓ(ν) + 1) | `proofs/upper_bounds.md` §4 | paper proof |
| Equal-length chain formula: μ_𝒩(ν, w) = signed count of admissible unit-bump chains | `proofs/chain_formula.md` §1–§2; `proofs/upper_bounds.md` §2–§3 | paper proof |
| Involution and bound on the equal-length (L=) and +1 (L+) layers: \|μ_𝒩(ν, w)\| ≤ x^ℓ C(x)^{\|w\|−\|ν\|}, C(1.55) ≈ 5.22 | `proofs/upper_bounds.md` §5–§6 | paper proof |
| Assembly lemma (the top value through unit-bump walks) | `proofs/upper_bounds.md` §9 | paper proof |
| 2-bin lemma | `proofs/upper_bounds.md` §10 | paper proof |
| Theorem 11.1: two-part cores, \|μ((p,q) ∪ 1^m, (k))\| ≤ P(k)·5.22^m | `proofs/upper_bounds.md` §11 | paper proof |
| Theorem 12.1: fixed number ℓ of parts, \|μ(ν ∪ 1^m, (k))\| ≤ D_ℓ P_ℓ(k)·5.22^m | `proofs/upper_bounds.md` §12 | paper proof |
| Walk bound, i.e. conjecture (W2) for weights C > 5.2193: Σ_y \|W_k(ν, y)\| 6^{−(\|y\|−\|ν\|)} ≤ 14^{d(ν)} and Σ_y \|W_k(ν, y)\| C^{−(\|y\|−\|ν\|)} ≤ 14151^{d(ν)} for C ≥ 5.22 (d = number of distinct part sizes; uniform in the number of parts, terminal endpoints included) | `proofs/walk_bound.md`; first proof `reviews/ANS-073-codex-walk-bound.md` §2; `lean/A369713.lean`, namespace `Walk` | (W2): paper proof (Codex; refereed and repaired by Claude); involution and fixed-walk count machine-checked, terminal truncation and R-weighted extension unformalized |
| Assembly bound: \|μ(ν ∪ 1^{k−\|ν\|}, (k))\| ≤ 14^{d(ν)} 6^{k−\|ν\|} B_k; hence S(k) ≤ C^k for some C iff B_k ≤ D^k for some D (B_k: largest merge correction or terminal value) | `proofs/walk_bound.md` §4 | paper proof (Codex; refereed by Claude) |
| Theorem 12.1 without the polynomial: \|μ(ν ∪ 1^m, (k))\| ≤ D′_ℓ · 6^m with D′_ℓ independent of k (two-part cores: ≤ 28224 · 6^m) | `proofs/walk_bound.md` §4 | paper proof (Claude, single reading) |
| One exceptional part: μ(r, s^m) = (−1)^m for positive r ≠ s and m ≥ 0; pure-repeat values are 1, −1, 0, … | `proofs/results_2026-12-06b.md` §3; `reviews/ANS-075-codex-terminal-values.md` §2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two exceptional parts: exact recurrence and rational generating functions for μ(p, q, s^m), p, q ≠ s; all sizes positive, m ≥ 0, including p = q and p + q = s | `proofs/results_2026-12-06b.md` §3; `reviews/ANS-075-codex-terminal-values.md` §2, Theorem 2.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fibonacci evaluations: μ(r², s^{2j}) = 1 − 2F_{j+1}, μ(r², s^{2j+1}) = F_{j+3} − 1 for positive r ≠ s and j ≥ 0; exact gap-one formulas also hold | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, Corollary 2.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md`; `lean/A369713.lean`, `partition_mu_two_equal_even`, `partition_mu_two_equal_odd` | both displayed Fibonacci formulas machine-checked (Lean); gap-one formulas retain their refereed paper status |
| Uniform two-exception bound: \|μ(p, q, s^m)\| ≤ u_1(m) ≤ 5φ^{m/2}, p, q ≠ s; for each fixed congruent gap the root growth is √φ | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, Corollary 2.3; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Four explicit terminal families for all a, b ≥ 0: (2², 3^b), (3², 2^a), (1, 3, 2^a), and (1, 2, 3^b) | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, (2.15); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-part merge correction: M_k((p,q)) = 0 for p,q ≥ 2 and k ≥ p+q+2; no large-part hypothesis is needed | `proofs/results_2026-12-06b.md` §4; `reviews/ANS-075-codex-terminal-values.md` §2, (2.16); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Terminal ordering majorant refuted: \|μ(3², 2^{22})\| = 287 > 276; one-one version gives 176 > 171; no fixed multiple of the ordering count suffices | `proofs/results_2026-12-06b.md` §5; `reviews/ANS-075-codex-terminal-values.md` §3; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Dilation preserves upper intervals and top Möbius values: [x,(k)] ≅ [rx,(rk)] for every positive integer r | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4, Theorem 4.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Terminal reduction: T_0(k) ≤ T_k ≤ B_k ≤ S(k) ≤ p(k)T_0(2k), k ≥ 3; exponential bounds for all four are equivalent, with T_0(n) ≤ D^n ⇒ S(k) ≤ (2D²)^k | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional two-size reduction: a mass bound C_2^{\|x\|} for every no-ones two-size partition implies (U2) with A = C_2⁴ and B = C_2² | `proofs/results_2026-12-06b.md` §6; `reviews/ANS-075-codex-terminal-values.md` §4, (4.5); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact finite merge system: (I + K_k)M_k = H_k T_k^{vec}, with K_k nilpotent and M_k = Σ_{j≥0}(−K_k)^j H_k T_k^{vec} | `proofs/results_2026-12-06b.md` §7; `reviews/ANS-075-codex-terminal-values.md` §5, Proposition 5.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Equal-mass kernel is strict coarsening incidence; I + K_k^(0) is zeta and its inverse contains T_0 values; mass/slack-only absolute row norms are ≥ p(a)−1 at 2^a | `proofs/results_2026-12-06b.md` §7; `reviews/ANS-075-codex-terminal-values.md` §5, Proposition 5.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Packing (2^a,3^b) into a no-ones partition z of the same mass: L(z) ≤ b ≤ H(z) and b ≡ L(z) mod 2, with L,H defined in the summary | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, (6.1); referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Avoiding a two-twos merge: exact residue-class survivor set and zero Möbius sum for a ≥ 2, a+b ≥ 3 | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, Proposition 6.1; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Avoiding a two-threes merge: survivors are exactly the no-ones partitions of mass 2a+3b with b odd parts; zero Möbius sum for b ≥ 2, a+b ≥ 3 | `proofs/results_2026-12-06b.md` §8; `reviews/ANS-075-codex-terminal-values.md` §6, Proposition 6.2; referee `reviews/ANS-082-codex-referee-of-ANS-075.md` | paper proof (Codex; refereed by Codex, separate run) |
| Universal elementary chain bound: a(n) ≤ K!(K−1)!, K = Ω(n), n > 1 | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 1; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Elementary bounded-exponent theorem: e_i ≤ E ⇒ a(n) ≤ E^{2K}n²/K ≤ n^{2+2 log₂ E}/K and a(n) ≤ C_E n²/K, with an explicit effective C_E; follows from the chain count | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 2; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Cube-free bound: a(n) ≤ n²/Ω(n), hence a((p_1⋯p_r)²) ≤ (p_1⋯p_r)⁴/(2r) for arbitrary distinct primes | `proofs/results_2026-12-06b.md` §9; `reviews/ANS-077-codex-general-n.md` Theorem 3; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional core packing: deleting one fixed prime gives an order isomorphism with exact transverse filling; deleting all singletons gives a packing model but not the scalar survivor rule | `proofs/results_2026-12-06b.md` §10; `reviews/ANS-077-codex-general-n.md` “The vector core construction”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional survivors: equal-length survivors are unit bumps, forbidden exactly by consecutive exponents in one transverse fiber (at least two prime factors) | `proofs/results_2026-12-06b.md` §10; `reviews/ANS-077-codex-general-n.md` Lemma 4; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional assembly: exact local recurrence and finite signed-walk unrolling, with fewer-core-part merge corrections (at least two prime factors) | `proofs/results_2026-12-06b.md` §11; `reviews/ANS-077-codex-general-n.md` Lemma 5; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Directional walk bound: Σ_y \|W(ν,y)\| R^{−h} ≤ [x(R+1)/(R−C_x)]^{d(ν)}, x > 1, R > C_x = 1+1/(x−1)+x²; in particular 14^{d(ν)} at R = 6, with no dimension factor | `proofs/results_2026-12-06b.md` §12; `reviews/ANS-077-codex-general-n.md` Theorem 6; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Vector-extension counterexamples: simultaneous deletion, other-coordinate increments, consecutive total degrees, and noncontiguous fiber ordering fail; explicit witnesses in the summary | `proofs/results_2026-12-06b.md` §13; `reviews/ANS-077-codex-general-n.md` “Exact counterexamples to other extensions”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Shuffle bounds: Sh(e) ≤ H(n) ≤ 2^{K−1}Sh(e), H(n) ≤ n^ρ, ζ(ρ)=2; the exponential-times-H and exponential-times-Sh conjectures are equivalent | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The appropriate conjectural scale”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional color/product transfers give exponents ρ+log₂ B and ρ+log₂(DB) if S(k) ≤ B^k; product transfer with D=1 is false at five distinct primes (150 > 120); squarefree factorial growth rules out C^K alone | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The appropriate conjectural scale”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Residual equivalence: B_{e,i} ≤ a(n) ≤ H(n)14^K B_{e,i} ≤ n^{ρ+log₂14}B_{e,i}; for ω(n) ≥ 2 a polynomial bound is equivalent to min_i B_{e,i} ≤ n^b uniformly, using the corrected empty-maximum convention | `proofs/results_2026-12-06b.md` §14; `reviews/ANS-077-codex-general-n.md` “The exact remaining assembly gap”; referee `reviews/ANS-084-codex-referee-of-ANS-077.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-size cancellation: Σ_{t=0}^{min(a,b)} μ(r^{a−t},s^{b−t},(r+s)^t)=0 for positive r ≠ s and a,b ≥ 1; simultaneous monochromatic-merge upper sets intersect in the double-merge upper set | `proofs/results_2026-12-06b.md` §15; `reviews/ANS-081-codex-repeated-size.md` §2, Theorem 2.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md`; `lean/A369713.lean`, `partition_two_size_cancellation`, `merges_two_size_pair_intersection` | machine-checked (Lean) |
| Collision-free two-color interval: with g=gcd(r,s), the scalar and colored intervals are isomorphic if a < s/g or b < r/g | `proofs/results_2026-12-06b.md` §16; `reviews/ANS-081-codex-repeated-size.md` §3, Proposition 3.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Closed exceptional-part recursion: distinct candidates from exceptional groupings and zero/one attachments, with an exact coefficient test excluding arithmetic collisions; strictly decreases total length | `proofs/results_2026-12-06b.md` §17; `reviews/ANS-081-codex-repeated-size.md` §4, Theorem 4.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Elementary scalar chain bound: \|μ(z)\| ≤ N!(N−1)! for every nonempty partition of length N | `proofs/results_2026-12-06b.md` §18; `reviews/ANS-081-codex-repeated-size.md` §5.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| At most J ≥ 1 exceptional parts plus one repeated size: \|μ(z)\| ≤ [J(J+1)]^{ℓ(z)−1}, uniform in all sizes; two-size strips use J=min(a,b) | `proofs/results_2026-12-06b.md` §18; `reviews/ANS-081-codex-repeated-size.md` §5.2, Theorem 5.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform repeated-multiplicity growth: for j normalized exceptions and c > ρ_j = 1/(2^{1/j}−1), \|μ(p_1,…,p_j,s^m)\| ≤ A_j(c)c^m with explicit size-independent constants; convergence for \|t\| < 2^{1/j}−1 | `proofs/results_2026-12-06b.md` §19; `reviews/ANS-081-codex-repeated-size.md` §5.3, Theorem 5.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed residue formula (prior mechanism): one part nondivisible by q ≥ 2 and M other parts with multiplicities c_i gives μ = (−1)^M M!/Π c_i! | `proofs/results_2026-12-06b.md` §20; `reviews/ANS-081-codex-repeated-size.md` §6; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed rational families: for distinct q-divisible repeated sizes r,s and j fixed exceptions with exactly one nondivisible occurrence and no overlap of other exceptions with r,s, the series is (−1)^{j−1}(j−1)!/Π e_i! · (1+x+y)^{−j} | `proofs/results_2026-12-06b.md` §20; `reviews/ANS-081-codex-repeated-size.md` §§6.1–6.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Per-part bases must diverge: C_d ≥ d−1 for d distinct sizes, even with a prefactor depending on a fixed terminal size set; exact balanced-multinomial family | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Necessary mass base: T_0(n) ≤ D^n for all n ≥ 2 implies D ≥ 4^{1/5} | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.2; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| No constant insertion factor, even after adding one to absolute values: zero-value and powers-of-two counterexamples | `proofs/results_2026-12-06b.md` §21; `reviews/ANS-081-codex-repeated-size.md` §7.3; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform absolute survivor majorant fails: C^{−j}B_j(C+1)−1 is unbounded for every fixed C > 0; its one-pair contribution already diverges | `proofs/results_2026-12-06b.md` §22; `reviews/ANS-081-codex-repeated-size.md` §9.1; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional replacement: \|μ(z)\| ≤ L^{ℓ(z)}ord(z) on no-ones partitions would imply their total absolute mass at n is ≤ (φ√L)^n; the premise remains conjectural | `proofs/results_2026-12-06b.md` §22; `reviews/ANS-081-codex-repeated-size.md` §9.3; referee `reviews/ANS-087-codex-referee-of-ANS-081.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed vector formula (prior mechanism): one marked factor and unmarked multiset λ give μ = (−1)^ℓ(λ)ord(λ), even when the marked coordinate exceeds one | `proofs/results_2026-12-06c.md` §2; `reviews/ANS-085-codex-columns.md` §2, (2.1); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Simple-prime column: a(p^a q)=2^a for distinct primes and a ≥ 0, with series 1/(1−2z); a(qN)=2H(N) for q ∤ N, N>1, hence a(qN) ≤ (qN)² | `proofs/results_2026-12-06c.md` §2; `reviews/ANS-085-codex-columns.md` §2, (2.2)–(2.5); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fixed m with a simple prime factor, p ∤ m: explicit rational series for a(p^a m), rate exactly 2, and a(p^a m) ≤ (p^a m)²; the rate does not assert a constant multiple of 2^a | `proofs/results_2026-12-06c.md` §2; `reviews/ANS-085-codex-columns.md` §2, (2.6)–(2.8); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two q-marked factors and one pure-p size: exact collision-sensitive recurrence and rational functions U_d for μ({p^u q,p^v q} ⊔ {p^s}^{[h]}) | `proofs/results_2026-12-06c.md` §3; `reviews/ANS-085-codex-columns.md` §3, (3.1)–(3.6); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Bottom of p^a q²: μ(2j,2)=1−2F_{j+1}, μ(2j+1,2)=F_{j+3}−1, with rational signed series and absolute growth rate √φ | `proofs/results_2026-12-06c.md` §3; `reviews/ANS-085-codex-columns.md` §3, (3.7)–(3.9); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| One transverse marked factor has absolute sector mass 2^a; consequently a(p^a m) ≥ 2^a for m>1 and p ∤ m | `proofs/results_2026-12-06c.md` §3; `reviews/ANS-085-codex-columns.md` §3, (3.10)–(3.11); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fixed directional core length: \|c_ν(s)\| ≤ D_L6^s and D*_L(5.22)^s with explicit constants independent of entries, dimension, and prime support | `proofs/results_2026-12-06c.md` §4; `reviews/ANS-085-codex-columns.md` §4, (4.1)–(4.5); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fixed-length and fixed-m bottom rate ≤ C*=inf_{x>1}(1+1/(x−1)+x²); minimizer satisfies 2x(x−1)²=1; prefactors may depend on m | `proofs/results_2026-12-06c.md` §4; `reviews/ANS-085-codex-columns.md` §4, (4.6)–(4.7); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact terminating directional core recurrence and coefficientwise finite column series; fixed-core series converge for \|t\|<1/5.22; the system need not be finite or rational | `proofs/results_2026-12-06c.md` §5; `reviews/ANS-085-codex-columns.md` §5, (5.1)–(5.4); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fixed transverse β: \|V(a,β)\| ≤ N_β(a+1)^{\|β\|}p(a), and first-coordinate dilation gives A(a,β) ≤ N_β(a+1)^{\|β\|}p(a)T_β(2a) | `proofs/results_2026-12-06c.md` §6; `reviews/ANS-085-codex-columns.md` §6, (6.3)–(6.6); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fixed-column equivalence: exponential bounds for A(a,β), the no-singleton maximum T_β(a), and directional residual maximum are equivalent; a separate merge estimate is unnecessary | `proofs/results_2026-12-06c.md` §6; `reviews/ANS-085-codex-columns.md` §6, (6.2), (6.7); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional p^a q² theorem: terminal assertion (T2) gives A(a,2) ≤ 2(a+1)²p(a)D^{2a} and, for a ≥ 1, ≤ (16D²)^a; one pure size satisfies (T2) with D=3 | `proofs/results_2026-12-06c.md` §6; `reviews/ANS-085-codex-columns.md` §6, (6.8)–(6.9); referee principal check 4; referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional fixed-column transfer: S(k) ≤ C^k implies a(p^a m) ≤ (p^a m)^{τ(m)log₂ C}, p ∤ m; scalar T_0(k) ≤ D^k gives exponent τ(m)(1+2log₂ D) | `proofs/results_2026-12-06c.md` §7; `reviews/ANS-085-codex-columns.md` §7, (7.1)–(7.5); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| No common a(p^a m) ≤ C^a for all m,a ≥ 1 without a prefactor: at a=1, squarefree m with r primes forces C ≥ r! | `proofs/results_2026-12-06c.md` §7; `reviews/ANS-085-codex-columns.md` §7, (7.6); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Scalar upper-interval embedding obstruction: mass M ≥ τ(n)−2, or ≥ τ(n)−1 for squares; hence no linear-mass embedding on n=(pq)^a | `proofs/results_2026-12-06c.md` §7; `reviews/ANS-085-codex-columns.md` §8, coatom argument; referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional two-color transfers: scalar S(k) ≤ C^k plus (CT2) gives base 2C; terminal bound (VT2) gives 4D²; residual bound (RM2) gives 56D | `proofs/results_2026-12-06c.md` §8; `reviews/ANS-085-codex-columns.md` §8, (8.1)–(8.6); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional global transfer: (CT) and S(k) ≤ C^k imply a(n) ≤ n^{2+log₂ C} and fixed-column limsup rate ≤ C | `proofs/results_2026-12-06c.md` §9; `reviews/ANS-085-codex-columns.md` §9, (9.1)–(9.2); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional weighted vector-terminal theorem: (WVT) implies a(n) ≤ D^{2Ω(n)}H(n) ≤ n^{2+2log₂ D} | `proofs/results_2026-12-06c.md` §9; `reviews/ANS-085-codex-columns.md` §9, (9.3); referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Unweighted dimension-independent vector-terminal base is impossible: {2u_1,…,2u_r} has degree 2r and Möbius magnitude (r−1)! | `proofs/results_2026-12-06c.md` §9; `reviews/ANS-085-codex-columns.md` §9, final obstruction; referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | paper proof (Codex; refereed by Codex, separate run) |
| Descending closure identity: fiber sums of the upper Möbius column are zero if the top is not fixed, and equal the image-poset column otherwise | `proofs/results_2026-12-06c.md` §10; `reviews/ANS-086-codex-residue-transform.md` §2, Lemma 1; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Coprime p,q ≥ 2: residue parametrization of all pi+qj=k; exact packing criterion (p^a,q^b) ≤ λ iff semigroup membership and R(λ) ≤ a, S(λ) ≤ b hold | `proofs/results_2026-12-06c.md` §10; `reviews/ANS-086-codex-residue-transform.md` §3, Lemma 2 and Theorem 3; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Residue normalization (p^R,q^S,(pq)^T) is a descending closure operator; its Möbius transform is exactly x+y+w−x^q−y^p | `proofs/results_2026-12-06c.md` §10; `reviews/ANS-086-codex-residue-transform.md` §3, Lemma 4 and Theorem 5; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| The (2,3) zero-T fiber uses exactly sizes 2,3,4,5,7 and gives an exact length-decreasing recurrence for μ(2^a,3^b), with extra sizes | `proofs/results_2026-12-06c.md` §11; `reviews/ANS-086-codex-residue-transform.md` §3.5, (9)–(10); referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| All-partition base-b transform: Σ_λ μ(λ)u^{Σ(λ_i mod b)}v^{Σ⌊λ_i/b⌋}=u+v−u^b for every b ≥ 2 | `proofs/results_2026-12-06c.md` §11; `reviews/ANS-086-codex-residue-transform.md` §4, Theorem 6; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Elementary improved scalar chain bound: \|μ(z)\| ≤ ℓ!(ℓ−1)!/2 for ℓ ≥ 2; length one has value one | `proofs/results_2026-12-06c.md` §12; `reviews/ANS-086-codex-residue-transform.md` §5.1, Theorem 7; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Bounded multiplicities: m_j ≤ M implies ℓ(ℓ+1) ≤ 2Mn and log max(1,\|μ(z)\|)=O(√(Mn)log(Mn+2)); subexponential for fixed M without genericity | `proofs/results_2026-12-06c.md` §12; `reviews/ANS-086-codex-residue-transform.md` §5.1, Corollary 8; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| One nondivisible exceptional part: μ(p^a,q)=(−1)^a for positive integers p ∤ q and a ≥ 0 | `proofs/results_2026-12-06c.md` §12; `reviews/ANS-086-codex-residue-transform.md` §5.2, Theorem 9; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Arithmetic identifications persist with distinct sizes; blockwise multiplicativity fails already on [(1,1,1,1),(2,2)], with value 0 instead of 1 | `proofs/results_2026-12-06c.md` §13; `reviews/ANS-086-codex-residue-transform.md` §§6.1, 6.3; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| A polynomial residue image alone cannot bound original coefficients: X_4−X_2² is invisible to the (2,3) transform | `proofs/results_2026-12-06c.md` §11; `reviews/ANS-086-codex-residue-transform.md` §8.1; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Conditional tree theorem: \|μ(z)\| ≤ Catalan_{ℓ−1}ord(z), or the stated sign-reversing matching, would imply \|μ(z)\| ≤ 5^{\|z\|−1}; the premise is open | `proofs/results_2026-12-06c.md` §13; `reviews/ANS-086-codex-residue-transform.md` §8.2; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | paper proof (Codex; refereed by Codex, separate run) |
| Explicit closed homogeneous kernel of the two-generator residue specialization; the polynomial identity determines only a coset, not the original series | `proofs/results_2026-12-06c.md` §14; `reviews/ANS-091-codex-kernel.md` §2, (2.1)–(2.4); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Eight-term mass-15 perturbation preserves all two-size cancellation, coprime two-generator and base-b identities, plus at-most-two-exception values and pointed residue formulas | `proofs/results_2026-12-06c.md` §14; `reviews/ANS-091-codex-kernel.md` §3.1; referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Infinite kernel: shifted perturbations allow independent arbitrary changes to μ(2^a,3^b) for all a,b ≥ 3 while retaining those identities; they need not satisfy the full Möbius recurrence | `proofs/results_2026-12-06c.md` §14; `reviews/ANS-091-codex-kernel.md` §3.2, (3.3)–(3.5); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Minimal losses for the (2,3) transform: mass 4 without length, mass 7 with length; first mutable two-size target after retaining two-exception values is (2³,3³), mass 15 | `proofs/results_2026-12-06c.md` §14; `reviews/ANS-091-codex-kernel.md` §3.3; referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Joint floor statistics recover partitions by divisibility inversion; separate base identities give only marginal sums, and length marking changes the polynomial identity | `proofs/results_2026-12-06c.md` §15; `reviews/ANS-091-codex-kernel.md` §4, (4.1)–(4.2); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Pairwise coprime d_i ≥ 2, h ≥ 2: generators g_i=(Πd_j)/d_i admit residue representations, descending closure, and exact coordinatewise packing inequalities | `proofs/results_2026-12-06c.md` §16; `reviews/ANS-091-codex-kernel.md` §5, (5.1), (5.3)–(5.4); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Multi-generator transform for that class: Σ_λ μ(λ)Πx_i^{R_i}w^T=Σx_i+w−Σx_i^{d_i}; generator-only normalization fails for ⟨3,4,5⟩ at mass 8 | `proofs/results_2026-12-06c.md` §16; `reviews/ANS-091-codex-kernel.md` §5, (5.2), (5.5) and final obstruction; referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Stronger necessary mass base: T_0(2m+3) ≥ 2^{m−1}/p(m), hence limsup T_0(n)^{1/n} ≥ √2 and any bound T_0(n) ≤ D^n requires D ≥ √2 | `proofs/results_2026-12-06c.md` §17; `reviews/ANS-091-codex-kernel.md` §6, (6.1)–(6.3); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Conditional sharp composition majorant: \|μ(λ)\| ≤ A^{ℓ(λ)}ord(λ) on no-ones partitions implies T_0(n) ≤ R^n and S(k) ≤ (2R²)^k, R=(1+√(1+4A))/2 | `proofs/results_2026-12-06c.md` §18; `reviews/ANS-091-codex-kernel.md` §7, (7.2)–(7.4); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Two-size missing signed-sum estimate is equivalent to the desired coefficient bound by cancellation; the residue identities alone do not establish it | `proofs/results_2026-12-06c.md` §18; `reviews/ANS-091-codex-kernel.md` §7, (7.1); referee `reviews/ANS-095-codex-referee-of-ANS-091.md` | paper proof (Codex; refereed by Codex, separate run (ANS-095)) |
| Exact sign failure in the p^a q² strip: first at a=14, μ({q,q} ⊔ p^{[8]} ⊔ (p²)^{[3]})=−208; none for 0 ≤ a ≤ 13 | `proofs/results_2026-12-06c.md` §13; `reviews/ANS-085-codex-columns.md` §11; referee `reviews/ANS-089-codex-referee-of-ANS-085.md` | numerical (Codex; independently reproduced by Codex) |
| Exact shortcut counterexamples: μ(1,2,3,4,5)=26 versus labeled value 24; μ(3^5,4²)=4 versus fixed-poset average 3; μ(1^6,2²,3^4)=148 violates rank sign | `proofs/results_2026-12-06c.md` §13; `reviews/ANS-086-codex-residue-transform.md` §6; referee `reviews/ANS-090-codex-referee-of-ANS-086.md` | numerical (Codex; independently reproduced by Codex) |
| Third row: Σ_{a≥0}m(a,3)x^a=P_3(x)/Q_3(x), with explicit coprime polynomials and denominator degree 15 | `proofs/results_2026-12-06d.md` §1; `reviews/ANS-093-codex-two-three-table.md` §1, Theorem 1; §3; referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Third-row/column symmetry: m(a,3)=m(3,a) for every a≥0 | `proofs/results_2026-12-06d.md` §1; `reviews/ANS-093-codex-two-three-table.md` §§2–3; referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Capacity-boundary lemma: a nonnegative reassignment with slack at least two exists iff two consecutive bump sites are occupied | `proofs/results_2026-12-06d.md` §2; `reviews/ANS-093-codex-two-three-table.md` §2.1, (2.3); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Three-exception merged sector: two-core values (−1)^{r+1}(r+1), endpoint counts k,u,i, and cancellation of one-core terms | `proofs/results_2026-12-06d.md` §2; `reviews/ANS-093-codex-two-three-table.md` §2.2, (2.4)–(2.6); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact three-exception gap recurrence and initial conditions, independent of common offset and of (s,p_0)=(2,3) or (3,2) | `proofs/results_2026-12-06d.md` §2; `reviews/ANS-093-codex-two-three-table.md` §2.3, (2.7)–(2.9); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Infinite gap-series system has a unique formal-power-series solution because every recursive term has positive degree | `proofs/results_2026-12-06d.md` §3; `reviews/ANS-093-codex-two-three-table.md` §3, (3.1); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| All three-exception gap series have explicit rational formulas with common denominator Q before reduction; includes every odd three-core over twos | `proofs/results_2026-12-06d.md` §3; `reviews/ANS-093-codex-two-three-table.md` §3, Theorem 2, (3.2)–(3.8); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact third-row limsup rate ρ^{−1/3}, where ρ is the smallest positive root of 1−3z−z²+z³ | `proofs/results_2026-12-06d.md` §4; `reviews/ANS-093-codex-two-three-table.md` §3.1, (3.9); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform third-row bound: \|m(a,3)\|=\|m(3,a)\|≤(4480/311)2^a<15·2^a for every a≥0 | `proofs/results_2026-12-06d.md` §4; `reviews/ANS-093-codex-two-three-table.md` §3.1, (3.10); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact two-size packing: for no-ones λ of mass 2a+3b, (2^a,3^b)≤λ iff Σ(2λ_i mod 3)≤a and Σ(λ_i mod 2)≤b | `proofs/results_2026-12-06d.md` §5; `reviews/ANS-093-codex-two-three-table.md` §4.1, (4.1)–(4.3); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact Möbius evaluation by unions of binary-merge descendant sets, with every distinct endpoint counted once | `proofs/results_2026-12-06d.md` §5; `reviews/ANS-093-codex-two-three-table.md` §4.2; referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Nonempty core over repeated twos: deduplicated survivor recurrence, with alternative packing detected by even residuals and one residual at least four | `proofs/results_2026-12-06d.md` §5; `reviews/ANS-093-codex-two-three-table.md` §4.3, (4.5); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Pointed three-size slice (prior mechanism): μ(2^a,3,4^c)=(−1)^{a+c}binom(a+c,a), generating function 1/(1+x+z) | `proofs/results_2026-12-06d.md` §6; `reviews/ANS-093-codex-two-three-table.md` §7, (7.1); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Attribution correction: ANS-081 gives fixed-exception growth bounds, not general fixed-row rationality | `proofs/results_2026-12-06d.md` §9; `reviews/ANS-093-codex-two-three-table.md` §8.1; referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform pole radii alone do not control two-parameter growth: b!x^b/(1−x); a common circle with sup\|F_b\|≤AB^b is sufficient | `proofs/results_2026-12-06d.md` §9; `reviews/ANS-093-codex-two-three-table.md` §8.2, (8.1); referee `reviews/ANS-097-codex-referee-of-ANS-093.md` | paper proof (Codex; refereed by Codex, separate run) |
| Historical four-core obstruction resolved: the mixed cores (o,o+2d,2k), odd o≥3, d≥0, k≥3, now have the explicit formula in ANS-098 | `proofs/results_2026-12-06e.md` §4; `reviews/ANS-098-codex-all-rows.md`, (27)–(29); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-size data: all 384 nonempty pairs with 2a+3b≤65; independent referee recomputation only through mass 50 | `data/m23_table.tsv`; `proofs/results_2026-12-06d.md` §7 | numerical (Codex; referee coverage limited to the stated subrange) |
| Exact finite witnesses: m(5,8)=50≠47=m(8,5); m(6,7)=−57 violates rank sign; μ(2³,3⁶,4³)=141 also violates rank sign | `proofs/results_2026-12-06d.md` §7; `reviews/ANS-097-codex-referee-of-ANS-093.md`, numerical checks | numerical (Codex; independently reproduced by Codex) |
| Bounded rational, algebraic and differential ansatz exclusions for rows and bivariate/trivariate series; unrestricted bivariate/trivariate classes remain open; fixed-row rationality is now proved in ANS-098 | `proofs/results_2026-12-06d.md` §8; `reviews/ANS-093-codex-two-three-table.md` §§6–7 | numerical (Codex; rank computations not independently reproduced by referee) |
| Exact survivor recurrence for repeated minimum r≥1 and nonempty cores p_i>r, including degrees 0 and 1; same-length survival iff residue-wise bump sites are nonconsecutive | `proofs/results_2026-12-06e.md` §1; `reviews/ANS-098-codex-all-rows.md` Theorems 1–2; referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Positive homogeneous inverse H_j(p,q)=(−x)^hN(p,q), 0≤N≤3^h; cost-h endpoint sum ≤3^h binom(h+j−1,j−1) | `proofs/results_2026-12-06e.md` §2; `reviews/ANS-098-codex-all-rows.md` Theorems 3–4; referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform fixed-core bound: \|μ(p,r^a)\|≤D_j(R)R^a for R>3; explicit Stirling recursion for D_j and fixed-j limiting rate ≤3 | `proofs/results_2026-12-06e.md` §2; `reviews/ANS-098-codex-all-rows.md` (17)–(21); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Sharper fixed-j rate Γ_j≤3^{1−1/j}; Γ_5 is certified between 1.75328749 and 1.75328751, an upper bound rather than the exact fifth-row rate | `proofs/results_2026-12-06e.md` §3; `reviews/ANS-098-codex-all-rows.md` (22)–(24); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Every fixed-core series F_p^(r) is rational for p_i>r; every fixed forward two-size row is rational without coprimality; F_0=x−x² | `proofs/results_2026-12-06e.md` §3; `reviews/ANS-098-codex-all-rows.md` Theorem 5; (51); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exact absolute-position/gap state counts, raw bump norm (1+t)^b−1, and Dyck transfer dimension/norm Cat_c with rank 2^{c−1} | `proofs/results_2026-12-06e.md` §3; `reviews/ANS-098-codex-all-rows.md` (45)–(48); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Mixed odd/odd/even three-core formula with common denominator dividing (1+x)³(1−x²)(1−x²−x⁴)² | `proofs/results_2026-12-06e.md` §4; `reviews/ANS-098-codex-all-rows.md` (27)–(29); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Fourth-row identity F_4=P_4/Q_4, reduced degrees 103/108 and order-108 recurrence; exact growth ρ^{−1/4} and sign (−1)^a m(a,4)>0 for a≥19 are conditional on that certificate-dependent identity in the independent review | `proofs/results_2026-12-06e.md` §5; `reviews/ANS-098-codex-all-rows.md` Theorem 6; (30)–(40); referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run; degree-108 certificate not independently reproduced) |
| Fifth row: exact two-resolvent expression and explicitly specified finite constant-coefficient recurrence; reduced scalar denominator uncomputed | `proofs/results_2026-12-06e.md` §6; `reviews/ANS-098-codex-all-rows.md` Theorem 7; referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | paper proof (Codex; refereed by Codex, separate run) |
| Transfer extends to an indecomposable semigroup generator u and cores in the semigroup excluding u; the same inverse and coefficient bounds apply | `proofs/results_2026-12-06e.md` §7; `reviews/ANS-102-codex-reverse-transfer.md` §§1–2; referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Reverse transfer: for r<s, r∤s, a,b≥1, \|μ(r^a,s^b)\|≤min(D_b(R)R^a,D_a(R)R^b); forward estimate remains valid when r divides s | `proofs/results_2026-12-06e.md` §7; `reviews/ANS-102-codex-reverse-transfer.md` (9)–(12); referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Third-row symmetry m(a,3)=m(3,a) proved by transfer correspondence for all a≥0; general transposition is false | `proofs/results_2026-12-06e.md` §7; `reviews/ANS-102-codex-reverse-transfer.md` §3; referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Explicit amplitude improvement: D_j(R)≤2^{j−1}(j!)²((R+1)/(R−3))^{(j(j+1)−2)/2}; hence \|μ(p,u^a)\|≤4^j(j!)²(4j+3)^a | `proofs/results_2026-12-06e.md` §8; `reviews/ANS-102-codex-reverse-transfer.md` §6, (25)–(28); referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Exponential region: for r<s, r∤s and min(a,b)²≤max(a,b), \|μ(r^a,s^b)\|≤40^{a+b}; for divisible sizes the forward region b²≤a is proved | `proofs/results_2026-12-06e.md` §8; `reviews/ANS-102-codex-reverse-transfer.md` (29)–(30); referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Mass-preserving inversion F=c−UBF; inverse-zeta row at s^b has only 1 and −1; resulting equal-core identity leaves mixed cores of the same length | `proofs/results_2026-12-06e.md` §9; `reviews/ANS-102-codex-reverse-transfer.md` §4; referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Two-size cancellation for every positive distinct r,s and a,b≥1, with no coprimality or nondivisibility hypothesis | `proofs/results_2026-12-06e.md` §9; `reviews/ANS-102-codex-reverse-transfer.md` §5; referee `reviews/ANS-105-codex-referee-of-ANS-102.md`; `lean/A369713.lean`, `partition_two_size_cancellation`, `merges_two_size_pair_intersection` | machine-checked (Lean) |
| Core-length-only exponential bound is impossible: μ(6,12,…,3·2^j)=(−1)^{j−1}(j−1)!; constructed D_j are also nonexponential in j at fixed R | `proofs/results_2026-12-06e.md` §9; `reviews/ANS-102-codex-reverse-transfer.md` §7; referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Uniform absolute row-norm bound A_b(R)≤A^b is equivalent, after changing constants, to \|m(a,b)\|≤C^{a+b}; the weighted contraction premise is unproved | `proofs/results_2026-12-06e.md` §9; `reviews/ANS-102-codex-reverse-transfer.md` (34)–(35); referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Three-size bound with j=b+c; conditional distinct-size budgets C^ℓA^{d²} and C^{Σ i m_i}A^{d(d+1)/2} imply mass bases √C A² and CA | `proofs/results_2026-12-06e.md` §10; `reviews/ANS-102-codex-reverse-transfer.md` §8; referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper proof (Codex; refereed by Codex, separate run) |
| Scaled-core identity Σ_e x^{h(e)}F_Q^(r)=μ(λ), s≥2, s∤r, with indistinguishable choices and no binomial factors | `proofs/results_2026-12-06e.md` §11; `reviews/ANS-106-codex-rescaling-kernel.md` §1, Theorem 1 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Rescaling bump-choice count ≤(j+1)exp(2√(2j)); all positive-degree terms preserve mass ra+sj, so smaller-mass induction does not close | `proofs/results_2026-12-06e.md` §11; `reviews/ANS-106-codex-rescaling-kernel.md` §§1–2 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Explicit kernel at every (2^a,3^b), a,b≥3, preserves all scaled-core identities through target mass and all smaller-mass values while changing the target arbitrarily | `proofs/results_2026-12-06e.md` §11; `reviews/ANS-106-codex-rescaling-kernel.md` §3, Theorem 2 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Mixed-core strict correction: P_1(3,3,5)=δ_(3,3,7)+δ_(3,5,5)−δ_(5,8); omitting it gives −2 instead of μ(2,3,3,5)=−3 | `proofs/results_2026-12-06e.md` §12; `reviews/ANS-106-codex-rescaling-kernel.md` §4 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Simultaneous-transfer identity Σ_Eμ=Σ_Dμ; at (2²,3²,5) the intersection defect is exactly {(7,8)}, so the sum is −1 | `proofs/results_2026-12-06e.md` §12; `reviews/ANS-106-codex-rescaling-kernel.md` §5, Theorem 3 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Conditional mixed-core norm criterion B_b^(r,s)(R)≤A^b gives \|μ(r^a,s^b)\|≤R^a(A+1)^b; candidate B_b^(2,3)(4)≤3^b remains conjectural | `proofs/results_2026-12-06e.md` §13; `reviews/ANS-106-codex-rescaling-kernel.md` §6 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Conditional mass contraction and distinct-size budget would imply T_0(n)≤D^n; neither required expansion nor cancellation bound is established | `proofs/results_2026-12-06e.md` §13; `reviews/ANS-106-codex-rescaling-kernel.md` §7 | paper proof (Codex; refereed by Codex, separate run (ANS-109); gcd-one example requires b≥2) |
| Long-row and diagonal data: row four through 270, row five through 110, diagonal through 20; m(20,20)=302011977998222 was not independently recomputed | `proofs/results_2026-12-06e.md` §14; `reviews/ANS-098-codex-all-rows.md` numerical sections; referee `reviews/ANS-101-codex-referee-of-ANS-098.md` | numerical (Codex; referee coverage limited to row four through 24, row five through 22, diagonal through 12) |
| Fourth-row tail beyond 270 at weight 4 is <1.134·10^(−14); the resulting norm enclosure depends on inherited finite coefficients | `proofs/results_2026-12-06e.md` §14; `reviews/ANS-102-codex-reverse-transfer.md` §9, (41)–(42); referee `reviews/ANS-105-codex-referee-of-ANS-102.md` | paper tail bound refereed by Codex; finite-data-dependent enclosure not independently certified |
| Finite candidate \|m(a,b)\|≤3^{a+b} passes all 741 available points, including the long rows and diagonal through 20; no infinite bound follows | `proofs/results_2026-12-06e.md` §14; `reviews/ANS-106-codex-rescaling-kernel.md` §8 | numerical (Codex; report refereed in ANS-109; 69 nonempty pairs through mass 26 independently checked, not all 741) |
| Separating-part formula: if v ∉ {Σ ε_i u_i : ε_i ∈ {−1,0,1}}, then μ((v, u_1, …, u_r), (k)) = (−1)^r r!/Π m_s! | `reviews/ANS-073-codex-walk-bound.md` §4.1 | paper proof (Codex; refereed by Claude) |
| Exactly one part not divisible by d: μ = (−1)^r r!/Π m_s!, e.g. μ((2^a, 4^b, 3), (2a+4b+3)) = (−1)^{a+b} C(a+b, a); total mass of this family 2^{⌊k/d⌋} (d ∤ k); vector version with coordinate moduli, mass 2F(N) | `reviews/ANS-071-codex-blind-attack.md` §2–§3; `reviews/ANS-073-codex-walk-bound.md` §6.2 | paper proof (Codex; refereed by Claude) |
| a(n) ≤ S(τ(n) − 1) (the factorization poset is an upper interval of P_{τ(n)−1}); any realization as an upper interval of some P_K needs K ≥ τ(n) − 2 (K ≥ τ(n) − 1 for squares) | `reviews/ANS-071-codex-blind-attack.md` §5; `reviews/ANS-073-codex-walk-bound.md` §6.1; `lean/A369713.lean`, `a_le_partitionMass` | a(n)≤S(τ(n)−1) machine-checked (Lean); realization lower bounds retain their refereed paper status |
| Elementary bounds: \|μ(x, (k))\| ≤ 2^{ℓ−2}(k−1)!/(k−ℓ)!, S(k) ≤ p(k) 2^{k−2}(k−1)!, a(n) = n^{O(log log n)} | `reviews/ANS-071-codex-blind-attack.md` §6 | paper proof (Codex; refereed by Claude) |
| Chain-count obstruction: (1^{d²}, 2^d) has ≥ d!·Π_{j<d}(j!)² = exp(½ k log k − O(k)) saturated chains to the top | `reviews/ANS-071-codex-blind-attack.md` §7 | paper proof (Codex; refereed by Claude) |
| (M) ∧ (U2) ⇒ S(k) ≤ (2e^c max(√A, B))^k | `reviews/ANS-073-codex-walk-bound.md` §5 | paper proof (Codex; refereed by Claude) |
| Generic cores: μ(ν ∪ 1^m, (k)) = (−1)^{ℓ+m−1}(ℓ+m−1)!/m! (the value is Mirzavaziri–Yaqubi Thm 6; new: the genericity criterion that identifies the intervals) | `proofs/upper_bounds.md` §13 | paper proof |
| Stratum identity: for 2 ≤ v < k and every j, Σ_{z ⊢ k, Σ⌊z_i/v⌋ = j} μ(z, (k)) = 0 | `proofs/upper_bounds.md` §14 | paper proof |
| μ(1^k, (k)) = 0 for k ≥ 3 (vanishing clause of Conjecture 8 for prime powers; apparently contained in Babson–Hersh Prop. 5.1, for which Krstic 2026 reports an apparent discrepancy at (4,1), (5,1), (6,1), (7,1,1) — the two-line direct proof here does not use Prop. 5.1) | `proofs/basic.md` §0; `proofs/results_2026-12-12a.md` §3 | paper proof |
| Cores p^a: the merge layer vanishes; μ(2^a, (k)) = −Σ_{r≥1} μ(3^r 2^{a−r}, (k)) | `proofs/merge_vanishing.md` §1–§2 | paper proof |
| Crosscut identity over merge types | `proofs/crosscut.md` §1 | paper proof |
| μ(ν, (k)) = −Σ_y G(ν, y)·X̃(y, (k)) | `proofs/crosscut.md` §2 | paper proof |
| Balanced-6 theorem: μ_𝒩(4^d 3^b 2^c, 6^a) = (−1)^b C(a+c, b) T(c+d, c); μ(2^a 1^{4a}, (6^a)) = Catalan C_a | `proofs/basic.md` §4 | paper proof (single reading) |
| 2-saturated reduction; exact recursion for bins of any size v | `proofs/basic.md` §3, §5 | paper proof (single reading) |
| Two large parts: exact gap recursion with one defect | `proofs/two_large_parts.md` | paper proof |
| Peak rule for the rows on {4,5,6}^a | `conjectures.md` §1 | conjecture (all 80 shapes with a ≤ 6) |
| Dominant-part formula μ(x, (k)) = (−1)^{ℓ−1}(ℓ−1)!/Π c_i! (special case of the separating-part formula below) | `reviews/ANS-073-codex-walk-bound.md` §4.1; `proofs/basic.md` §0 | paper proof (Codex; refereed by Claude) |
| a(16) = a(81) = 4, a(36) = a(64) = 10 (agree with Mirzavaziri–Yaqubi and the Left to Solve statement, not with the OEIS listing 5, 5, 11, 11) | `compute/mu_ind.py` | numerical |
| Exact S(k), S±(k), max\|μ\| for k = 1..69 (k = 61 omitted until an independent cross-check is done) | `data/S_table.tsv` | numerical |

## Negative results

Each with its concrete counterexample in `negative_results.md`:

1. R2.H1 (sign alternation) is false: n = 93312 = 2^7·3^6, μ = −57 (§1). That sign alternation fails for
   integer partitions is due to Ziegler (1986); for prime powers our first explicit failure is at k = 22.
2. R2.H2 (sub-additivity of signed sums) is false at n = 2^42, 2^43, 2^44 (§2).
3. The sign clause of Conjecture 8 fails at n = 93312, a smaller counterexample than 2^7·3^7 (§3). The value
   −57 is now confirmed by five independent computations, and the rule also fails at p^k q^k (7 ≤ k ≤ 20)
   and p^(k+1) q^k (6 ≤ k ≤ 19) in the computed data (`proofs/results_2026-12-11a.md` §0,
   `proofs/results_2026-12-11b.md` §0). Krstic 2026 (Zenodo, Theorem 1(c)) gives the same value
   (`proofs/results_2026-12-12a.md` §2).
4. No local split/merge involution on merge chains: three chains 322 → 63 at k = 10 (§4).
5. Lemma (I) "inv ≤ C·r on critical chains" is false: x = 2³1^n, inv ≈ r²/8 (§5).
6. Key injectivity for critical chains fails at k = 16 (x = 4·3·2⁴·1) (§6).
7. The lexicographic Morse route cannot give C^k: skippable-chain counts have per-step rate 2.67 → 4.30 for
   k = 20 → 60 (§7).
8. Convolution submultiplicativity fails for ν = (2,2) (§8).
9. Shift invariance fails for cores with three or more parts (§9).
10. "D_ℓ ≤ C^ℓ" fails on staircase cores (§10).
11. "y_a^{1/a} → e" is doubtful: Δ ln y_a exceeds 1 from a = 13 on (§11).
12. The sign-reversing involution of ANS-120 Theorem 1 does not extend to repeated mixed blocks:
    w({(2,1),(2,1)}) = 1 (§12; ANS-128, not refereed).
13. The Björner–Walker/Crapo complementation identity fails in V_(a,b): first at (a,b) = (3,2), ν = 2 against 1
    (§13; ANS-128, not refereed).
14. The Björner–Wachs–Welker fibre theorem cannot be applied directly to the orbit map Π̄_n → V̄_(a,b):
    at (5,2) it would give β_d ≤ 3, but β_d = 4 (§14; ANS-132, not refereed).
15. The thin-block family does not determine the diagonal: max |M|^(1/(a+b)) ≤ 1.392 in the computed range against
    about 2.18 for |ν(k,k)|^(1/2k); and "deg P_b = b" (ANS-129) fails at b = 4, degree 7 (§15; ANS-130, not refereed).
16. No product bound for two-block lower intervals: β_top((0̂,{u,v})) ≤ K β(u)β(v) fails for every K; at
    x = {(1,i),(1,i)} the ratio is at least F_(i−1) (§16; ANS-135, not refereed).
17. Conjecture G (ANS-132) is false for upper intervals: W̄(v) has H̃_3 = 30 in dimension 5 for
    v = {(3,0),(2,0)^2,(1,1)^2,(1,0),(0,2),(0,1)} in V_(10,5), and H̃_3 = 6 for the one-colour (8,7,4,3,3,2,2,1)
    (§17; ANS-139, not refereed). Concentration for the full V̄_(a,b) is not refuted by this example; it is refuted by
    Krstic's data at (8,6) (item 21).
18. The coatom induction breaks at the step k = R−2: the required surjectivity (S_k) is not implied by any condition
    on proper intervals, and fails for some upper intervals (§18; ANS-139, not refereed).
19. The perturbation expansion in ζ_r − ζ does not reach PL: r(c) is not a product of step counts, and the
    multiplicative surrogate μ_(ζ_r) differs from PL ((5,0): −1 vs 0; (5,2): −5 vs 3; (6,2): 8 vs −3) (§19; ANS-142,
    not refereed).
20. No orbit-space (Burnside / regularisation) construction gives ν: if X/G ≅ Δ(V̄_(a,b)) and χ(X^g) = χ(Δ(Π̄_n)^g)
    for all g, then χ̃(Δ(V̄_(a,b))) = PL, false at (5,2) (ν = 4, PL = 3) (§20; ANS-142, not refereed).
21. Top-two concentration for V̄_(a,b) is false (Krstic's data (numerical, not reproduced here; ANS-145, not refereed)): first at (8,6) (d = 11), where H̃_9 has rank 1
    at odd primes and 4 at p = 2, H̃_10 = 400, H̃_11 = 226; also (8,7), (9,6), (8,8), (10,6)–(13,6). It holds for two
    colours with a+b ≤ 13 and for (7,7), (9,5), (10,4). With three or more colours it fails integrally from n = 10
    ((4,4,2): 2-torsion at d−2) and rationally from n = 11 ((4,4,3), (5,4,2)); (4,4,2) and (4,4,3) were reproduced
    numerically here with separate code (ANS-148, not refereed), (8,6) is not reproduced; (5,4,4) has homology at d−3 and
    (4,4,4,2) torsion at d−4. Torsion occurs at the primes 2 and 3, not only in H_(d−1) (§21).

## Open

- **R1.H1** (S(k) ≤ C^k) and the root problem (a(n) ≤ n^c) are open.
- What remains after the proved reductions: prove T_0(n)≤D^n for all n≥2, where T_0(n) is the
  maximum absolute top Möbius value on partitions without ones. This is equivalent to the scalar
  exponential problem; it implies S(k)≤(2D²)^k. The balanced region a≈b for μ(r^a,s^b), in particular
  m(a,b)=μ(2^a,3^b), remains open. Every fixed forward row is now rational, with limiting rate at most 3,
  uniformly in the number of fixed cores; the amplitudes are not controlled exponentially in that number.
  For r<s with r∤s, min(a,b)²≤max(a,b) gives |μ(r^a,s^b)|≤40^{a+b}; for r|s the proved region is b²≤a.
  The degree-108 fourth-row identity and its exact growth and signs retain the ANS-101 qualification:
  its computational certificate was not independently reproduced. The reduced fifth-row denominator
  and exact fifth-row rate remain uncomputed. The numerical value m(20,20)=302011977998222 is now available,
  but was not independently recomputed by ANS-101.
  The separately refereed ANS-091 kernel leaves the stated aggregate identities insufficient. ANS-106
  (refereed by Codex, separate run, ANS-109) extends this obstruction to its scaled-core identities through
  each target mass while preserving smaller-mass values. Its gcd-one example at lines 201–205 needs b≥2;
  the main claims are unchanged. These kernels concern restricted identities, not the full Möbius recurrence.
  ANS-110, refereed in ANS-114, gives exact lower-fibre/link corrections and subexponential fibre counts;
  singleton-fibre contractibility requires q>bottom, and μ=−Φ(−1) requires z≠(n).
  ANS-115, refereed in ANS-118, reduces defects to cores without 2 or 3 and proves m=ν for a≤3 or b≤2.
  The two sufficient bounds |ν(a,b)|≤A^(a+b) and K(a,b)≤B^(a+b), with
  K=Σ_(bottom<q<top)|e_q μ_P(q,top)|, remain open. The source bound is also necessary for official main
  at n=p^a q^b for fixed distinct primes. ANS-120, refereed in ANS-123, gives an exact recurrence for ν over
  mixed cores and the b=2 strip; exact data through ν(20,20) force A≥2.2149… and show that the finite
  observation |ν(a,b)|≤2^(a+b) fails from a+b=27. In that range the growth looks exponential (about 2.8 per
  unit of a+b); slowly superexponential growth is not excluded. Each fixed row satisfies
  limsup_a |ν(a,b)|^(1/a)≤3 (ANS-119 draft, refereed in ANS-125; sharpened to ≤3^(1−1/b) in the completed ANS-119,
  refereed by Codex in a separate session in ANS-167), but with a factorial amplitude; by symmetry
  a uniform amplitude bound is equivalent to the source bound, and positive majorants cannot supply it. The
  sufficient signed statements (P1) and (P3) of ANS-125 are open. In the computed range (34 pairs; ANS-127, not
  refereed) the homology of the open intervals of V_(a,b) sits in the top two dimensions d=a+b−3 and d−1.
  **Correction (2026-12-12):** the conjecture that this holds for all a,b (published here as CONJECTURE, together
  with Conjecture G of ANS-132 for upper intervals and "overtaking = sign change") is refuted: Conjecture G by
  ANS-139 (upper intervals; not refereed), and top-two concentration for V̄_(a,b) itself by Krstic's data (numerical, not reproduced here; ANS-145, not refereed),
  first at (8,6) with H̃_9 ≠ 0 (d = 11). It holds in those data for two colours with a+b≤13 and for (7,7), (9,5),
  (10,4); "overtaking = sign change" describes that range only. So no conjecture on the degrees of the homology
  of V̄_(a,b) remains standing here (the coatom mechanism of ANS-133 §C, undercut by its own §F, only describes
  generators). What remains open is the source bound |ν(a,b)|≤A^(a+b) and its equivalent forms: a
  uniform row-amplitude bound (ANS-125), an exponential bound on ν−PL with PL=E(a,b) of ANS-120 (25) (ANS-140),
  and |Σ_c (−1)^(dim c)(r(c) − 1)| ≤ A^(a+b) for the chain-lifting multiplicities r(c) of ANS-120 (26) (ANS-142,
  not refereed). Stronger sufficient statements are open too: an exponential bound on the total Betti number
  Σ_i β_i over all dimensions, or an acyclic matching with exponentially many critical cells. Proved along the way:
  Δ(S̄)≃Δ(V̄) for all a,b and V̄_(a,1)≃S^(a−2) (ANS-133 §§A–B, refereed in ANS-136); a coatom inequality bounds β_d
  by the top Betti numbers of the coatom lower intervals, but the product bound for those fails (ANS-135, not
  refereed); the coatom induction breaks at the last step (ANS-139, not refereed); r(c) counts levelled forests
  (ANS-142, not refereed). See `proofs/results_2026-12-12b.md`.
  Krstic's question for λ = (a,3) remains open: ANS-150 §B reduces it to three lemmas (the reduction is refereed
  ACCEPT in ANS-152); of the three lemmas, Lemma 1 is proved, by hand and independently by computer (by hand:
  ANS-161, refereed in ANS-163, `proofs/results_2026-12-12f.md`; by computer: ANS-154, refereed in ANS-156 and ANS-160,
  `proofs/results_2026-12-12e.md`), Lemmas 2 and 3 are open. Lemma 2 is certified only in finitely many cases, and
  both remaining lemmas come down to surjectivity over ℤ between top homologies of lower intervals. The wedge is
  Progress (`proofs/results_2026-12-12g.md`): Lemma 2 holds for l = 1 and for l ≥ a − l by hand (refereed by Codex in a separate
  session, the second regime relative to unrefereed inputs of an earlier round), and for a − l ≤ 7 computer-assisted
  (unrefereed); the boundary map is onto over ℤ for a ≤ 13 (exact computation, unrefereed). For a ≤ 30, S_{a,3} is CL-shellable by explicit certificates (ANS-171; independently re-verified in ANS-174), which gives the wedge for a ≤ 30. For general a: computer-assisted proof claimed in the revised ANS-171 §7, refereed by Codex in ANS-175, ANS-176, ANS-181 (final verdict: proved, computer-assisted; no human check).
  known for a ≤ 10 by computation (computer-assisted (exact; not independently re-run); ANS-150, ANS-151; not independently refereed). The case λ = (a,2) is answered by Theorem A
  (`proofs/results_2026-12-12d.md`; refereed internally, not peer-reviewed).
  Extending the Theorem-1 involution to repeated mixed blocks and the complementation formula are impossible
  (ANS-128, not refereed); see `proofs/results_2026-12-11c.md`. ANS-116, refereed in ANS-117, proves nonshellability for a,b≥5
  and superexponential raw chain counts; cancellation with controlled survivors remains possible.
  The positive matching-polynomial exponential bound is unproved. The necessary base D≥√2 is no upper bound.
  For multiplicative factorizations, whole columns with a simple prime in fixed transverse m are rational
  with rate two. The entire p^a q² column and arbitrary fixed powerful m remain open. Bounded exponents
  satisfy the elementary paper bound a(n)≤C_E n²/Ω(n), C_2=1. Lean proves the official bound with c=2
  for every n with a simple prime factor, and c=2(E+1) for every fixed exponent cap E, retaining c=2 for E=2.
  What remains for unrestricted main is one c uniform over all powerful n>1 (every prime exponent ≥2),
  as the maximum exponent grows; n=1 is covered. The scale a(n)≤C^{Ω(n)}H(n) also remains open.
  See `proofs/results_2026-12-11a.md` and `proofs/results_2026-12-07a.md` for the current inventories and
  “What remains”, with earlier inventories
  retained as historical records. The terminal ordering majorant remains false (287>276); exponential-loss
  ordering and Catalan-tree bounds remain sufficient but unproved. (M), (U2), (W1), and the unresolved
  range of (W2) retain their status in `conjectures.md`.
- The data (`data/S_table.tsv`): log₂ S(k)/k rises from 0.78 (k = 22) to 1.02 (k = 44) and about 1.22 (k = 67),
  with jumps of the step ratio near k = 23 and 45; the step ratio is about 2.0 at k = 69. The data do not decide
  between exponential and superexponential growth.

## Layout

- `lean/`: unchanged Lean source and a README with verbatim statements, versions, and compilation instructions.
- `proofs/`: paper proofs and statement inventories (each file headed by its status).
- `negative_results.md`, `counterexamples.md` (the R2 counterexamples in detail), `conjectures.md`.
- `data/`: `S_table.tsv` (exact S(k)), `y_a.tsv` (balanced-core growth), `h2_table.md`, per-core columns
  (`coredata_12_40.json`, `cM_*.txt`), the peak-rule rows (`rows_all.txt`), the skippable-chain counts
  (`skipdp_out.txt`) and the Morse-matching tables (`morse/`). The new `m23_table.tsv` contains
  all 384 nonempty pairs (a,b) with 2a+3b ≤ 65, with columns a, b, value; ANS-097 independently
  recomputed values only through mass 50. See `proofs/results_2026-12-06d.md` §7 for provenance.
  New CSVs `rows_b4_extended.csv`, `rows_b5_extended.csv`, and `diag_diagonal.csv` extend row four through
  a=270, row five through a=110, and the diagonal through 20. `data/README.md` records their schemas,
  algorithms, and independent referee coverage (row four through 24, row five through 22, diagonal through 12).
  `nu_source_table.csv` adds the source grid ν (not scalar m), with explicit `NOT_COMPUTED` entries;
  ANS-118 reproduced source diagonals through 9, not all 365 positive entries. `nu_diagonal.csv`,
  `nu_antidiagonal_max.csv`, `nu_rows_summary.csv` and `nu_table.csv` (ANS-122) extend ν to the diagonal
  through 20 and long rows; `gamma_rows.csv` and `nu_row_amplitudes.csv` give the row rates Γ_b and amplitude
  lower bounds for b≤15; `nu_sign_check.py` is the 24-line sign check for Conjecture 8.
  `nu_homology_table.csv` and `nu_support_sizes.csv` (ANS-127, not refereed) give the reduced homology of the
  open intervals of V_(a,b) for 34 pairs and the beat-core comparison with the support subposet.
  `nu_betti_table.csv` (ANS-127 addendum, not refereed) gives β_d and β_(d−1) for 41 pairs up to (10,4). Both
  tables agree with Krstic's independent computation (ANS-145, not refereed).
  `cert_4_4_torsion.json` and `cert_5_4_rational.json` (ANS-137, not refereed) are the integral certificates for
  (4,4) and (5,4) (later, independent confirmations of Krstic 2026 Theorem 1(a),(b)), checked by `compute/multiset_partition_homology.py`; SHA-256 sums are in `data/README.md`.
- `compute/`: the programs behind each table and claim; `compute/README.md` has a one-line usage note per program.
  `compute/b3_lemma1/` holds the programs of the computer-assisted proof of Lemma 1 for b = 3 (author's and Claude
  referee's), with its own README on how to run them.
- `reviews/`: reports by OpenAI Codex, the earlier referee report by Claude, and separate Codex
  referee reports ANS-082, ANS-084, ANS-087, ANS-089, and ANS-090. ANS-091 is refereed by Codex, separate run (ANS-095); ANS-093 is refereed by Codex, separate run (ANS-097).
  The published copies preserve original line numbers. Statement inventories and review qualifications
  are in `proofs/results_2026-12-06b.md`, `proofs/results_2026-12-06c.md`,
  `proofs/results_2026-12-06d.md`, `proofs/results_2026-12-06e.md`, and `proofs/results_2026-12-06f.md`.
  ANS-098 was refereed in ANS-101 with the degree-108 certificate qualification; ANS-102 in ANS-105.
  ANS-106 was refereed in ANS-109: its gcd-one example at lines 201–205 requires b≥2; main claims stand.
  ANS-110 was refereed in ANS-114, with the two endpoint qualifications above. ANS-115 was refereed in
  ANS-118 with partial numerical coverage: the specific 59,962 matching polynomial was not reproduced.
  ANS-116 was refereed in ANS-117, including its full 325-pair numerical domain. ANS-103, ANS-108,
  and ANS-113 report the three successive Lean files. ANS-120 (Codex, blind) was refereed by a separate
  Claude instance in ANS-123 (no error found). ANS-122 is a numerical report by Claude, published as an
  English translation of its Japanese original; its addendum (k=20, a second lineage for k=16,17, row
  amplitudes) is translated after the unchanged first 158 lines. ANS-119 is an unfinished Codex draft on the
  fixed rows of ν: the Codex run stopped when its usage allowance ran out, and there is no final answer. It is
  published only as the object of the Claude referee report ANS-125 (two GAPs, no error; the referee had read
  the draft beforehand). ANS-125 §2.4 withdraws the diagonal-rate guess 3.2–3.3 in ANS-123 line 93; the data
  give about 2.80. ANS-127 (homology of the intervals; Claude, published as an English translation of its
  Japanese original), ANS-128 (signed cancellation; Claude) and ANS-129 (Claude, blind; its theorems are
  independent rediscoveries of ANS-120) are **not refereed**. The addendum to ANS-127 (lines 137–224, translated),
  ANS-130, ANS-133 and ANS-135 (Claude) are **not refereed** either; in ANS-132 Lemmas 1–2 and Props. 1, 3 were
  refereed by a separate Claude instance in ANS-135 (ACCEPT), its numerical claims and Conjecture G are not refereed
  (Conjecture G was later found false for upper intervals, ANS-139);
  the published ANS-129 carries an editorial
  note after its line 119 on the degree correction. ANS-136 (referee of ANS-133 §§A–B, ACCEPT, and a literature
  check) and ANS-137 (integral certificates) are by Claude and **not refereed**; the published ANS-133 carries an
  editorial note after its line 113. ANS-139 (Conjecture G false for upper intervals; coatom induction) and
  ANS-140 (orbit model) are by Claude and **not refereed**; ANS-127 has a translated recheck section (lines 225–236),
  and the published ANS-132 and ANS-136 carry editorial notes on the correction of Conjecture G.
  ANS-142 (structure of the chain-lifting correction) and ANS-143 (literature check: Krstic 2026 answered
  Babson–Hersh Question 1.1 first) are by Claude and **not refereed**; the published ANS-136 and ANS-137 carry
  editorial notes on this priority correction.
  ANS-145 (comparison with Krstic's data; top-two concentration refuted) is by Claude and **not refereed**; the
  published ANS-127 and ANS-139 carry editorial notes on this correction.
  ANS-147 (referee of ANS-139 and ANS-128) and ANS-148 (referee of ANS-130 §3 and ANS-142; reproduction of Krstic's
  (4,4,2), (4,4,3)) are by Claude and **not refereed**; ANS-147's part on ANS-128 is by the author of ANS-128 and is
  not an independent referee. The published ANS-128, ANS-130 and ANS-139 carry editorial notes on these results, and
  the editorial notes of ANS-142 and ANS-145 were updated.
  ANS-150 (Theorem A for λ = (a,2); reduction of λ = (a,3) to three lemmas) is by Claude; ANS-152 is its referee
  report by a separate Claude instance (ACCEPT for both parts; ANS-152 itself not refereed). Both copies carry
  editorial notes. The data report ANS-151 (Claude) cited there is included in its version corrected for the six points of ANS-156 Part 2 (ANS-156, frozen: ACCEPT). The status labels of
  ANS-150 for b = 3 are corrected per ANS-152 Part E (mathematics unchanged), and its internal status notes
  §§B.5–B.6 are replaced by a short "open; work in progress" paragraph.
  ANS-159 (OpenAI Codex) is an independent referee report on Theorem A (MINOR; its repairs are applied in
  `proofs/results_2026-12-12d.md` §1 and listed there in §5). ANS-154 (b = 3: Lemma 1 for all a; Lemma 2 partial) is
  by Claude; ANS-156 (a separate Claude instance) and ANS-160 (OpenAI Codex) are its referee reports. None of these
  reports is itself refereed; all copies carry editorial notes.
  ANS-161 (OpenAI Codex) proves Lemma 1 for b = 3 by hand; ANS-163 (a separate Claude instance) is its referee report
  (§§1–5 only); ANS-155 (Claude) is the data report in which its recursions were found. ANS-161 §6, ANS-163 and
  ANS-155 are not refereed; all three copies carry editorial notes.
  ANS-158, ANS-162 and ANS-166 (OpenAI Codex, rounds 1, 3 and 4) are progress reports on Lemmas 2 and 3; ANS-167 (OpenAI Codex, the same model, in a
  separate session) referees ANS-162 §§1–3 and the completed ANS-119; ANS-165 (Claude) is a data report on Lemma 2;
  ANS-155 is published in its extended version. ANS-170 (Claude, a separate session of the same model family as the
  project lead) referees ANS-158: ACCEPT WITH REPAIRS, three expository gaps closed in the report, no error found; its
  check scripts are in `scripts/referee158/`. ANS-171 (Claude) is the working note on recursive atom orderings of S_{a,3} for a ≤ 30, with programs in `scripts/rao/` and certificates in `data/rao_certificates/`; ANS-174 (OpenAI Codex) is its independent check (`scripts/rao-referee/`). The all-a extension (ANS-171 §7) has programs in `scripts/rao-all-a/`, the type table in `data/rao_types/`, and the referee reports ANS-175, ANS-176, ANS-181 with programs in `scripts/rao-all-a-referee/`; ANS-178 is an exploration for b = 4, 5. ANS-162 §§4–8, ANS-166, ANS-167, ANS-170 and ANS-165 are not refereed; all
  copies carry editorial notes. `reviews/ANS-119-codex-rows.md` is the completed ANS-119; the unfinished draft stays as
  `reviews/ANS-119-codex-rows-draft.md`.
  `proofs/results_2026-12-12g.md` is the latest inventory; `proofs/results_2026-12-12f.md` contains the proof of Lemma 1 by hand,
  `proofs/results_2026-12-12e.md` the computer-assisted proof of Lemma 1, and
  `proofs/results_2026-12-12d.md` the full proof of Theorem A.
  The earlier inventory retains the two corrections to ANS-077.
- `compute/referee/`: the referee's independent check programs and their outputs.

## License and credits

Apache License 2.0 (LICENSE). See NOTICE. Produced with Claude (AI-assisted); the walk bound
(`proofs/walk_bound.md`) and the results credited to `reviews/ANS-071…`, `reviews/ANS-073…` were first found by
OpenAI Codex and refereed by Claude. Reports ANS-075, ANS-077, and ANS-081 were written by OpenAI Codex
and refereed by separate Codex runs ANS-082, ANS-084, and ANS-087. ANS-085 and ANS-086 were likewise
refereed in separate Codex runs ANS-089 and ANS-090; ANS-091 in ANS-095; and ANS-093 in ANS-097.
ANS-098 was refereed in ANS-101, with the explicit qualification that the degree-108 fourth-row certificate
was not independently reproduced. ANS-102 was refereed in ANS-105; its finite-data-dependent norm enclosure
was not independently certified. ANS-106 was refereed by Codex, separate run (ANS-109), with the minor
correction b≥2 in its gcd-one example. ANS-110 was refereed in ANS-114, requiring q>bottom for
singleton-fibre contractibility and z≠(n) for μ=−Φ(−1). ANS-115 was refereed in ANS-118; the particular
59,962 matching polynomial and the full source grid were not independently reproduced there.
ANS-116 was refereed in ANS-117, including all 325 declared numerical cases. ANS-120 (Codex, blind)
was refereed by a separate Claude instance in ANS-123; ANS-122 is a numerical report by Claude. The
unfinished Codex draft ANS-119 was refereed by Claude in ANS-125, not blind. ANS-127, ANS-128 and
ANS-129 (blind) were written by Claude and are not refereed; so are the addendum to ANS-127 and
ANS-130, ANS-133, ANS-135 (Claude). ANS-132's Lemmas 1–2 and Props. 1, 3 were refereed by Claude in
ANS-135 (ACCEPT); its numerical claims and Conjecture G are not refereed. ANS-133 §§A–B were refereed by
Claude in ANS-136 (ACCEPT); ANS-136 and ANS-137 are not refereed; so are ANS-139, ANS-140, ANS-142, ANS-143, ANS-145 and the recheck
section of ANS-127, except that ANS-147 and ANS-148 (Claude; themselves not refereed) referee the proof parts of
ANS-139 (ACCEPT; the Betti numbers of its counterexamples not reproduced), ANS-130 §3 and the proofs of ANS-142 (ACCEPT;
an omission in the ANS-142 table). ANS-147 also re-verifies ANS-128, by the same author, so not independently.
ANS-150 (Claude; Theorem A and the b = 3 reduction) was refereed by a separate Claude instance in ANS-152 (ACCEPT;
ANS-152 itself not refereed); the b = 3 numerics of ANS-150 were not re-checked there. ANS-150 §A was also
refereed by OpenAI Codex in ANS-159 (MINOR; repairs applied). ANS-154 (Claude) was refereed by a separate Claude
instance in ANS-156 (ACCEPT for §§3–4; the repair of the induction in §4.3 was written by that referee and checked
by the author; §5 not refereed) and by OpenAI Codex in ANS-160 (§3 MINOR, the rest ACCEPT). The data report ANS-151 (Claude) was checked for
consistency and labelling in ANS-156 Part 2 (MINOR, six points, on an earlier version); the last paragraph of the
frozen ANS-156 confirms the six fixes and gives ACCEPT for the published version. Its programs were not re-run by a referee.
The recursions for Lemma 1 (b = 3) were first found numerically in ANS-155 (Claude; data report, not refereed); the
proof by hand is by OpenAI Codex (ANS-161), refereed by a separate Claude instance in ANS-163 (ACCEPT, one minor table
correction; ANS-161 §6 not refereed). ANS-162 (OpenAI Codex) §§1–3 and the completed ANS-119 (OpenAI Codex) were
refereed by OpenAI Codex in a separate session in ANS-167 (ACCEPT for both; the referee is the same model as the
author); ANS-158 (Codex) was refereed by Claude in a separate session in ANS-170 (ACCEPT WITH REPAIRS; no human has checked it); ANS-166 (Codex) and ANS-165 (Claude) are not refereed. Conjecture G of ANS-132 was found false for upper intervals (ANS-139); the earlier statements
are kept and marked as corrected. No novelty is claimed, except for Theorem A, and only within the literature
search recorded in ANS-152 Part A (`proofs/results_2026-12-12d.md` §0). Babson–Hersh Question 1.1 was answered first by
A. Krstic (Zenodo, 2026); the certificates here confirm that answer. The
editorial updates themselves performed no new mathematical audit, Lean execution, or numerical
reproduction; the latest one compared quoted numbers with the published CSV files.
`lean/A369713.lean` was written by OpenAI Codex and recompiled by Claude; no human has read it.
Only the items listed in “Machine-checked (Lean)” are machine-checked. The summaries and patches were
edited by Codex (earlier updates) and by Claude (the 2026-12-11 update), with publication check by Claude;
the reports retain their reading-independence qualifications.
No human has checked the proofs. The human owner of this repository decided to publish it.
