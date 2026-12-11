# ANS-143 (Claude): literature after Babson–Hersh Question 1.1

Written 2026-12-12 00:10 JST (from `date`). No computation. No personal data or local paths were sent to external services.
Working notes: not included in this repository.

## Main finding: Question 1.1 already has a published negative answer (preprint, 29 Nov 2026)

**Source.** A. Krstic, "The poset of partitions of a multiset is not always a wedge of top-dimensional spheres".
- Zenodo, DOI 10.5281/zenodo.24662811, dated 29 November 2026, CC-BY, preprint (OpenAlex lists it as unpublished).
- I found it through OpenAlex's list of works citing Babson–Hersh (41 citing works).
- Text read: the LaTeX source of the record, retrieved through a web-fetch tool.
  - The PDF text did not extract, so the quotes are by section, not page.
  - Zenodo returned 403 to direct curl.

**Object.** Intro: "The resulting poset P_λ is the quotient Π_n/S_λ of the partition lattice by a Young subgroup: its elements are the
S_λ-orbits of set partitions … (Its order complex should not be confused with the quotient complex Δ(Π_n)/S_λ, which is a different
object.)"
- Δ_λ is the order complex of the open interval (0̂,1̂), of dimension n−3.
- This is exactly our V_{a,b} and Δ(V̄_{a,b}).

**Theorem 1 (verbatim).** "The answer to Question 1.1 is negative. More precisely:
(a) For λ=(4,4) (n=8, dim Δ_λ=5), the group H̃_4(Δ_λ;Z) contains an element of order 2. Consequently Δ_λ is not homotopy equivalent to
a wedge of spheres of any dimensions.
(b) For λ=(5,4) (n=9, dim Δ_λ=6), the group H̃_5(Δ_λ;Z) has a direct summand isomorphic to Z; in particular H̃_5(Δ_λ;Q)≠0.
(c) For λ=(7,6) …, μ(0̂,1̂)=χ̃(Δ_λ)=−57<0."

**Certificates (§"Certificates").**
- (b): an integral 5-cycle z on 552 simplices and an integral 5-cocycle φ with φ(z) = −1.
- (a): a 5-chain w with ∂w ≡ 0 mod 2, and a mod-2 cocycle that is odd on z = ½∂w.
- (a) is also formalized in Lean 4.
- The Smith normal form for (4,4) gives H̃_4 = Z/2, H̃_5 = Z^8, and H̃_i = 0 for i ≤ 3.

**Their search statement.** "… neither addresses Question 1.1, of which we know no previous answer."

**Further computations (computational, no certificates).**
- 254 shapes were run with a minimal projective resolution over the incidence algebra.
- Primes used: 2, 3, 5, 7, 10^9+7 and 2^31−1 for 246 shapes; 2, 3, 2^31−1 for the other eight.
- Findings:
  - n ≤ 7: top-dimensional homology only.
  - n = 8: (4,4), (4,2,2) and (2,2,2,2) have 2-torsion in H̃_4.
  - (5,4): (β5, β6) = (1, 14).
  - "Every computed shape (a,b) with b≥4 other than (4,4) has homology below the top dimension"; for example (7,6) has (β9, β10) = (189, 132).
  - 3-torsion occurs for (9,6), (6,6,3), (11,6), (12,6), (13,6).
  - Shapes (a,2) and (a,3) with a ≤ 16 have top-dimensional homology only.
- **Babson–Hersh Proposition 5.1.** They state it is contradicted: (4,1), (5,1), (6,1) and (7,1,1) satisfy λ_1 > 3(ℓ−1) but have μ ≠ 0.
  - The (4,1) case is worked by hand.
  - They write: "We have not located the source of this discrepancy and therefore cannot say whether it bears on the proof of
    [BH, Theorem 5.1]".

**Relation to our claims.**
- (i) 2-torsion in V̄_{4,4} and (ii) a rational class below the top in V̄_{5,4} are both Krstic's Theorem 1(a),(b). They are proved
  there by integral certificates and predate our claims.
- Values agree where they overlap: (4,4) torsion in H̃_4; (5,4) (1,14); (7,6) (189,132), which matches the χ-based β_{d−1} = 189 in
  ANS-127.
- So the public statement "(4,4)·(5,4) answer Question 1.1 negatively; no published answer found within our search" is outdated. It
  should cite Krstic as prior work (my recommendation; I did not touch the public repository).
- The same preprint cites two GitHub sources for the failure of the Mirzavaziri–Yaqubi sign conjecture: a repository dated 27 Nov 2026
  with a Lean-checked value −57 for 2^7·3^6, and an issue dated 19 Nov 2026 for 2^7·3^7. Whether either is ours I did not check.
- Not covered by Krstic: nothing there addresses homology two or more degrees below the top (our Conjecture G, ANS-139) or upper intervals
  W(v). The ANS-139 counterexamples to G for upper intervals are not contradicted. Whether they are new is still unchecked beyond this
  preprint.

## 1. Hersh–Kleinberg, Contemp. Math. (read in the primary source)

Preprint PDF from the author's page (plhersh.math.ncsu.edu/muquestions.pdf, 8 pp.). Page numbers are from the running heads.

- **p.2.** "A natural first question is whether this poset is shellable … This turns out not to be the case – the example of Ziegler
  which we include in Section 2 demonstrates that this is not possible."
  - Definition, same page: "the quotient poset Π_n/S_λ".
- **p.4.** "See [BH] for partial results and further open questions regarding the topology of the order complex for the poset of
  partitions of a multiset".
- **p.4.** §2: "Ziegler showed in [Zi, p. 218] that Π_n/S_n is not Cohen-Macaulay for n ≥ 19 … poset intervals are no longer products
  of smaller intervals coming from single blocks."
- **p.5.** Example 2.1 (Ziegler): a disconnected link.
- **pp.5–6.** "the order complex may not be the best complex to associate to this poset, that rather one should study a complex with μ'
  as its reduced Euler characteristic. It seems that this should be a boolean cell complex".
- **Absent.** No non-wedge example, no torsion, and no answer to Question 1.1. The words "refinement complex" do not appear.
  - The "complex with μ' as reduced Euler characteristic" is the closest idea.

## 2. Other sources checked

**Citing works of Babson–Hersh.** OpenAlex `cites:W2167574130` returned 41 works; I read all the titles. Only the Krstic preprint treats
multiset partition posets.
- Others with poset or partition themes:
  - composition poset (Sagan–Vatter);
  - poset of bipartitions;
  - permutation and consecutive pattern posets;
  - "Two inquiries about finite groups and well-behaved quotients" (arXiv 1803.08417);
  - Wachs' survey.
- I did not open the full texts of these, except Wachs.

**Wachs, "Poset topology" (arXiv math/0602226, full text extracted).**
- 0 occurrences of "multiset", "partitions of an integer" or "integer partition".
- Babson–Hersh is cited only as "A Morse theory version of lexicographical shellability" (§3.3).

**Hersh, "On optimizing discrete Morse functions" (arXiv math/0311270, full text).** No multiset partition topology. "multiset" occurs only
as "multiset of labels".

**Hersh, "Lexicographic shellability for balanced complexes" (arXiv math/0311262, full text), p.1.** "a partitioning for Δ(Π_n)/S_n … By
way of comparison, Ziegler showed in [Zi] that the quotient poset (Π_n/S_n) is not Cohen-Macaulay for n ≥ 19". This is about the
quotient complex, a different object.

**Abstracts only:**
- Arone–Brantner 1801.01491 and Donau 1202.4368 / 1204.2693: quotient spaces or complexes, a different object.
- Kozlov, "Collapsing along monotone poset maps" (math/0503416): general.
- Kozlov's "Collapsibility of Δ(Π_n)/S_n" (quotient complex) was not found on arXiv.

**Not checked in a primary source:**
- Kozlov, *Combinatorial Algebraic Topology* (book).
- Ziegler 1986 (JCTA; only the content quoted in Babson–Hersh and Hersh–Kleinberg).
- Sundaram.

**Search methods used:**
- arXiv API: au:Hersh; ti:/all: combinations of multiset, partition, Young, quotient, homotopy.
- OpenAlex: search and cites.
- Semantic Scholar: rate-limited, so no results.
- Web search: 3 queries.
- Zenodo: via a web-fetch tool, because direct access returned 403.

---

*Editorial note (added on publication; not part of the report; lines 1–118 unchanged except lines 4, 11 and 118, which were neutralized).* This report is **not refereed**. Following it, the statements of this repository on Babson–Hersh Question 1.1 were corrected on 2026-12-12: Krstic answered the question first, and the certificates published here are later, independently made confirmations of Theorem 1(a),(b) there. According to the description of the Zenodo record, the preprint also contains a computational check that the known counterexample to the Mirzavaziri–Yaqubi sign conjecture is minimal; this report does not discuss that check, and it was not examined here. See `proofs/results_2026-12-12a.md`.
