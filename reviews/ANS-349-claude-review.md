# Referee report on ANS-349 (hand analysis of the rank-four inputs)

Referee: Anthropic Claude, 2026-12-23, 23:20 JST. Programs are in [`v26/rank4/`](../scripts/general-intervals/v26/rank4/):
`r4.py` (diagrams D -> P of the six classes, automorphisms, principal lifts), `enum4.py` (all presentations with a Delta core
in a range), `att.py` (Section 4 invariants), `s8.py` (Section 8, variants). Everything was written from the definitions,
on top of the referee's own definitions-only interval code; nothing of ANS-349 or of the earlier enumeration was imported.

## Verdict

No error found. Every numerical claim in tables (7), (8), (16), (17) and in Section 10 was reproduced. The case analyses of
Sections 2, 3.1, 4 and 7.4 were tested exhaustively on 108,956 presentations, with no exception. Three places are compressed
and should be expanded before the argument is cited as a hand proof (G1-G3 below). None of them affects a conclusion.
The dependency statement of Sections 5.3 and 9 is accurate: Theorem 9.84 still depends on Proposition 9.43 (global rank four),
on Theorem 9.51(b), on the finite part of Theorem 4.1 and on (C1)-(C4) of `lifting.md`.

## 1. Section by section

| Section | Verdict | Comment |
|---|---|---|
| 1, statement of (E) and (1) | CORRECT | (E) is Theorem 9.51(b) in its template form, together with (U1). |
| 2, realizations of (2) | CORRECT | "Every realization has a triple of sum 3c" is stated as "it follows". The reason: a pair of sum 3c must be pq, so s = 3c. The remaining sums {2c, 3c} then force the triple to have sum 3c. The "one residual occurrence" case gives ccc or cxe *as value multisets* (the residual value equals c, x or e). The final uniqueness needs only the two-pair argument, not all of Theorem 9.27. |
| 3, models; 3.1, exhaustion | CORRECT | Sub-cases for s = c+e: r = ce gives C4. r disjoint from the core with p != q gives C2. r = pp, or r = x(2e-c), gives C3. The partner of x is 2e-c, which is never a core value. Both C3 variants occur and give isomorphic diagrams (99 and 159 cases). See G1 for the C1 case. |
| 3.2, family counts and fibres | CORRECT (counts); fibre claim compressed (G1) | All |D|, |P| reproduced, and the fibres are exactly those listed. |
| 3.3, coatom table (8) | CORRECT | Reproduced (row by row). Note: V = down{aaa,aa} is the rank-three class "aaaa" of Theorem 9.27 (a simple type, 5 elements). Item 2 ("no aabc or abcd coatom") is still true, and Sections 4.1 and 7.4 only need aabc/abcd. |
| 4.1, attachment to 3c | CORRECT | Covers h in {c,x,e} too (then cxeh is aabc). For h = c the interval has 22 elements, the size of C1; it is the aabc coatom that excludes it. |
| 4.2, attachment to 2c | CORRECT | h = c: one realization, 14 elements. h in {x,e}: type E (P = cc, Q = xe, extra value in Q). New h: type C, plus two H coatoms. The uniqueness of their representative is correct: by Theorem 9.13, a second representative needs P, Q of equal sum, i.e. x+h = 2c. |
| 5.1, (E) => (U1)-(U3) | CORRECT | In (U3) with pq = xe: |D| = 9+18-6 = 21, |P| = 19, reproduced. |
| 5.2, (U1)-(U3) => (E) | CORRECT | Uses Lemma 1.1 at the level of values. |
| 5.3, relation to protection | CORRECT | The hand result is unprotected (template form) <=> (U1)-(U3). The step "a moved mark is unprotected" is Theorem 9.51(b), still computer-assisted. ANS-349 says so. |
| 6.1-6.4, consequences | CORRECT | 6.2: the "first step" remark is enough. A later merge of 2c or 3c with a block S of residual values gives a family into which {ccc s, xe} (or the 2c analogue) packs, for a single s in S, contrary to (U2). |
| 7.1, admissible subposets (16) | CORRECT | Reproduced: 11, 22, 34, 30, 20, 17. |
| 7.2, automorphisms | CORRECT; one sentence needs a reference (G2) | Groups S3, S3, C2xC2, C2, C2, S3 reproduced. Every automorphism is determined by its action on atoms in all six cases (computed). |
| 7.3, principal lifts, table (17) | CORRECT | All 30 entries reproduced. For every automorphism a and family f, f has a principal lift iff a fixes the mark, or f is admissible: 0 violations. Lifts: 68, 136, 140, 62, 42, 106. The image of Aut Q in Aut P is exactly the mark stabilizer, of order 2, 2, 2, 1, 1, 2. |
| 7.4, arbitrary presentations | CORRECT; relies on G1 for the C1 case | Exhaustive test below. |
| 8, the C5 statement | CORRECT | C5 has 5 elements of rank three. Exactly one has a single atom, the value of {333, 33}. |
| 9, remaining inputs | CORRECT | Accurate. Remark 9.89(b) of the paper needs rewording, but its conclusion stands: the all-rank proof still depends on the rank-four classification. What changes: Proposition 9.60 (template form and its consequences) and the six-class part of the base of Theorem 9.63 now have hand proofs. |

## 2. Gaps (none changes a conclusion)

**G1 (fibres for presentations sharing values; Sections 3.1, 3.2, 7.4).** In case C1 the residual pair r may share a value with
the core (r = cq, xq, xx, ...; 13,506 such presentations in the test range). "r is not a subpair of a core member, so the
diagram is the C1 model" shows that the formal down-set is the product. It does not show that there are no further fibres.
A short proof: equal values mean equal signatures (content and sums). Every family is X or X+r with X below A or below B.
- If one of two families with the same signature contains r and the other does not, then p and q lie in the content of core
  groups, and s is among their sums. Since s is not in {2c, c+x, c+e}, s = 3c. Then p and q would both be in {c,x,e}, which is
  impossible because no two of them sum to 3c.
- If both families contain r, or neither does, cancel r. This leaves the fibres of Delta (Theorem 9.27).

The same cancellation, with h in place of r, gives the extra fibre (6) in C2 and C3. ANS-349 writes "list the lower covers and
compare content"; that should be replaced by this signature argument, which also covers the variant presentations used in 7.4.

**G2 (automorphisms fixing all atoms; end of 7.2).** "The lower-cover descriptions above distinguish any elements that have the
same atom set" needs a reference. Theorem 3.3 (an element with at least two merged groups is determined by its lower covers) and
Theorem 3.5 (pairs with equal lower covers) reduce this to the pairs listed there. In the six intervals the only such pair is
u and k+k in C5, which ANS-349 does separate. Computed: in all six cases an automorphism is determined by its action on atoms.

**G3 (Section 2, compression).** As noted in the table: the "triple of sum 3c" step and the value-multiset reading of the
one-residual case should be written out (three lines).

## 3. Recomputation of (7), (8), (16), (17)

Standard presentations of Proposition 9.43; Delta = ({1,3^3,5},{6,9}).

| | Delta | C1 | C2 | C3 | C4 | C5 |
|---|---|---|---|---|---|---|
| realizations | 2 | 2 | 3 | 3 | 2 | 2 |
| \|D\| | 12 | 24 | 36 | 32 | 22 | 19 |
| \|P\| | 11 | 22 | 32 | 28 | 20 | 17 |
| ranks of P | 1,4,5,1 | 1,5,9,6,1 | 1,7,14,9,1 | 1,6,12,8,1 | 1,4,8,6,1 | 1,4,6,5,1 |
| nontrivial fibres | top 2 | rk3 2, top 2 | rk3 2, rk3 2, top 3 | rk3 2, rk3 2, top 3 | rk3 2, top 2 | rk3 2, top 2 |
| coatoms (8) | - | Delta, H, 3F, J | Delta, H, 5F, T_A, J | Delta, H, 5F, T_BC | Delta, 2H, 2F, L | Delta, 3H, V |
| families containing A | 1 | 2 | 2 | 2 | 2 | 2 |
| admissible (16) | 11 | 22 | 34 | 30 | 20 | 17 |
| \|Aut P\| | 6 | 6 | 4 | 2 | 2 | 6 |
| moving the mark | 4 | 4 | 2 | 1 | 1 | 4 |
| \|Aut Q\| | 2 | 2 | 2 | 1 | 1 | 2 |
| principal lifts | 68 | 136 | 140 | 62 | 42 | 106 |

Coatom types were identified by the invariants of Theorem 9.27 (number of atoms; lower-cover counts of the coatoms), which
distinguish the fifteen rank-three classes. Aut Q was computed as the automorphism group of the graph on D and P with the cover
relations and the map q. Principal lifts were tested directly: an order isomorphism from down(f) onto some down(f') with
q' gamma = alpha q. The table agrees with (7), (8), (16), (17) and with `branch.md` Section 2.

## 4. Exhaustive tests of the case analyses (integer values)

All presentations with a Delta core c^3xe, 2 <= c <= 16, 1 <= x < c, e = 2c-x, that are reduced and sum-free:
- (i) residual pair p <= q <= 48: 108,956 presentations. Realizations equal the list (3)-(4) in every case. The predicted model
  of 3.1 / 5.1 holds in every case: C1 105,624, C2 1,730, C3 258, C4 224, C5 112, the 19-element interval 112, two Delta coatoms
  896. "Holds" means the diagram D -> P is isomorphic to the standard model, or has the stated invariant for the last two.
  No presentation predicted as one model has an interval isomorphic to another C_i.
- (ii) attachments h <= 48, to 2c or to 3c: 9,362 presentations, none with interval isomorphic to a C_i. The invariants used in
  Section 4 hold in all 6,518 cases tested (c <= 14, h <= 45): aabc/abcd coatom for 3c; 14 elements and one realization for
  h = c on 2c; type E for h in {x,e}; T_BC and at least two H for new h.
- (iii) y = {5c}: 112 presentations, none isomorphic to a C_i.

Together with the reduction at the start of 7.4, this tests 7.4 completely within the range: every presentation of an interval
isomorphic to some C_i has the standard diagram. ANS-349 itself checked c <= 6, values <= 12.

## 5. Not checked

Vector-valued presentations (the arguments are stated for them; only integers were tested). The statements of Proposition 9.43
outside the six classes, Theorem 4.1 and (C1)-(C4) of `lifting.md`, which ANS-349 leaves as computer-assisted.
