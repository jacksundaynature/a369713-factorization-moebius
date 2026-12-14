# Source reconciliation ledger

Prepared before drafting `paper.md`; subsequently extended during the proof audit.
Status words refer to the source statement, not to a new computation.

| ID | Source / location | Discrepancy, omission, or different quantity | Resolution required in the paper |
|---|---|---|---|
| I01 | ANS-183 §§2–4; ANS-190 §1 | A clean whole proper part is not the all-interval CM property. | Define both; exhibit (8,2) and (4,4,1). |
| I02 | ANS-190 §§1–2; ANS-196 §1 | Containment is coordinatewise after sorting, not dominance; a core deletes multiplicity-one colours, not singleton blocks of a partition. | One convention throughout and a notation table. |
| I03 | ANS-183 §2; ANS-194 (18); ANS-195 §7 | Empty complexes and coincident endpoints require separate treatment; the double-block formula has range m >= 2. | Augmented degree -1; rank-zero cases declared separately; correct formula range if included. |
| I04 | ANS-190 §2 | Lower intervals need not be products, and block multiplicities do not determine upper intervals. | Give both counterexamples and the exact union-of-images description. |
| I05 | ANS-190 Lemma 1; ANS-203 §1 | Cancellation is valid for reserved singletons, not arbitrary common blocks. | Prove cancellation using occurrence groupings. |
| I06 | ANS-190 Lemma 2; ANS-183 §§2–3; ANS-184 | The fixed marked-block case is omitted by a whole-upper-interval argument. | Prove deletion is an interval isomorphism and handle growing blocks separately. |
| I07 | ANS-190 (10); ANS-184 | Contractible-subcomplex quotient is a homotopy equivalence, not necessarily an elementary collapse. | State cofibration justification and low-rank exceptions. |
| I08 | ANS-190 §4 vs ANS-193 §§3–5 | Obstruction f-vectors after vertex deletions differ from unreduced f-vectors; positive interval counts differ from the subset needing pi_1 checks. | Use the referee's raw five-witness table; distinguish 41,196 intervals from 12,321 connectivity checks. |
| I09 | ANS-190 §5 vs ANS-194/195 | All-twos m >= 6 was open in 190 and is claimed proved in 194/195. | Supply the complete all-m argument; do not describe the earlier partial result as final. |
| I10 | ANS-194 Lemma 2 | Fibre homology formula has no degree shift; the full-upper comparison is homotopy equivalence, not poset isomorphism. | Prove using the relative sequence and rank-preserving map. |
| I11 | ANS-194 Lemmas 3–4; ANS-195 §§4–6 | Quotient cell complex and orbit-poset complex are different; transfer includes stabilizer multiplicity. | Prove the two comparison maps and the chain norm explicitly. |
| I12 | ANS-194 Lemma 4, especially reference to ANS-186 | Double-detachment cancellation and compatibility of maps are compressed and outsource a proof. | Expand deletion, cone cancellation, relative pairs, fixed xx block, and unique upper lifts without outsourcing. |
| I13 | ANS-194 §computations vs ANS-195 §§7–8 | m=6 homology was not independently reproduced; raw 17,102,134,241 simplices are not the author's 6,699,332 generated reduction cells. | Do not use this optional calculation as an input; disclose scope if mentioned. |
| I14 | ANS-190 §6; ANS-193 §7; ANS-194/195 | 2,165,827-interval audit, 41,196 integral maxima, 59,522 field maxima, and 84,636 referee records have different scopes. | State only the input-specific author/referee coverage; never add overlapping counts. |
| I15 | ANS-196 §§2–3; ANS-198 | RAO preservation needs compatible recursive orders, not unrelated orders on each child; shellability needs a separate proof. | Include the strengthened induction and cone insertion construction. |
| I16 | ANS-196 §§4–6; ANS-198 | 274-element dual obstruction is valid but not smallest; referee gives 192-element witness. | Use the original certified witness for the theorem; report strengthening without calling the original erroneous. |
| I17 | ANS-196 §7 | Forward CL and dual CL differ; dual preservation with arbitrary simple colours is unproved. | Full forward classification only; dual scope stated exactly. |
| I18 | ANS-202 lines 463–484; ANS-203 §8 | Rank-three signature catalogue needs a translation argument for singleton–pair equalities. | Catalogue not needed here; record correction in provenance rather than import it. |
| I19 | ANS-202 line 521; ANS-203 §10 | “Two groupings” can mean two pair-type groupings, not two labelled occurrence assignments. | Say pair-type groupings for the two-hexagon interval. |
| I20 | Prior-work README vs ANS-193/196 | Ziegler full text unavailable; secondary bounds n <= 10 and n >= 19 do not assert a sharp threshold. | Required cautious novelty paragraph; no stronger priority claim. |
| I21 | Prior-work README; ANS-183 | Babson–Hersh hook Möbius vanishing statement conflicts with simple-colour examples; their whole-space theorem is not an interval theorem. | Give explicit (4,1) calculation, do not rely on the vanishing assertion. |
| I22 | REQ-190 original conjecture; ANS-190 | Original CM conjecture misses (8,2) and (15). | List these errors and how the interval computations caught them. |
| I23 | REQ-196 question; ANS-196/198 | CM does not imply CL: (3,3,3) is shellable but neither CL nor dual CL. REQ-196 asked a question, rather than asserting a conjecture. | Do not misattribute a false conjecture; use certified rejection rather than search failure. |
| I24 | REQ-208 P3 | Vanishing at one odd prime proves rational vanishing but does not prove vanishing at every odd prime; two modular ranks alone do not prove a nonzero rational class. | Require integral Smith data / localization certificates for odd-characteristic claims, and actual rational lower bounds for obstructions. |
| I25 | REQ-208 P1/P4 | A single torsion witness proves nonvanishing, not the entire reported group; exhaustive rejection can have a compact failed-prefix certificate. | Separate minimal theorem inputs from exact homology refinements; specify rejection checker. |
| I26 | Requested certificate paths | The standalone package is produced in a parallel task and may be incomplete at authoring time. | Define exact relative-path interface and dependency table; state actual availability, never claim a replay not performed. |
| I27 | Lean README / FactorizationOrder2.lean | Machine checking concerns order structure and Möbius compatibility, not CM, shellability or topology. | Exact declaration-to-paper table; no Lean run in this task. |
| I28 | REQ-185 original K; ANS-185 §1; ANS-187 A1 | The original clean-shape conjecture omitted the contractible one-colour family. | This and I22 are the two original conjecture errors. |
| I29 | ANS-185 lines 144–165; ANS-187 | Coatom attachment requires a strict intermediate endpoint. | Do not use that result; record the repaired hypothesis. |
| I30 | ANS-186 B9; ANS-187 | Double-detachment deletion is empty in the smallest unmarked-mass case. | Separate ranks <=2 and the fixed xx block before using contractibility. |
| I31 | ANS-193 literature audit vs Hersh–Kleinberg Example 2.1 | The assertion that the older example's lower endpoint is consistent throughout Hersh–Kleinberg is inaccurate: its prose also prints a mass-18 list, while its displayed pair sums require mass 19. | Use the correct list (6,5,3,2,2,1); record the typographical issue without relying on either erroneous prose list. |
| I32 | Older public README vs ANS-185 §2 | Older text leaves the global (a,3) wedge theorem open; later reports claim a computer-assisted proof on a support model. | Explain that this separate global result is not needed for the present classification and does not imply CL of V_(a,3). |

The manuscript will distinguish rederived mathematical proofs, historical computer-assisted inputs, fresh finite checks, and conjectures. An independent implementation is not independent human peer review. The supplied referee runs were not all blind.

## Final resolutions and replay scope

- I24 is resolved by supplying the historical integral records and referee engine and freshly replaying all 27,131 additional positive intervals. Modular prime 1009 data alone are not used for arbitrary odd characteristics.
- I25 is resolved by a new grouping-based checker for the archival failed-prefix certificates: all three negative and eleven positive recursive certificates pass. Exact obstruction homology remains separately distinguished from a single nonvanishing witness.
- I26: the completed core package is copied into this folder. Its whole-run status is recorded in `core_replay.log`; required integral and negative-recursive supplements are present as well. Historical alternative connectivity and second-shelling files are explicitly optional, not unfulfilled dependencies.
- The global $(8,2)$ example was independently recomputed: its whole proper part is a wedge of nine, not eight, seven-spheres. The draft numeral was corrected before release; this is not attributed to a source error.
- No classification statement was weakened. The Ziegler full-text limitation, lack of human verification, non-blind source review, and optional computations not reproduced remain explicitly disclosed.

## Operational limitation

An optional `ps` process-inspection command and the `sysctl` used at exit by `time -l` were sandbox-denied. Those diagnostic lines were abandoned. The wrapped verifier itself printed all five PASS lines, but its outer timing command exited 1; `core_resources.log` preserves that distinction. A separate direct verification run produced P1–P5 PASS and exit status zero, recorded in `core_direct_replay.log`. No denied diagnostic was bypassed or retried.
