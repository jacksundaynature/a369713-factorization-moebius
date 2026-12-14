# REQ-198: Referee report on ANS-196 (shellability classification of V_λ)

Answer file: `ANS-198-codex-referee-196.md`. Work folder: `research/codex/REQ-198` (write only there; do NOT read or
reuse programs in `research/codex/REQ-196` — write independent checkers; you MAY read the certificate DATA files
there (orderings, shellings) in order to verify them with your own checker).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs may run at the same time: keep each run
under ~20 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-196-codex-shellability.md` in full and its inputs
`ANS-190-…`, `ANS-193-…`.

Claims: (A) V_λ shellable ⟺ CM over Z ⟺ core ⪯ (14), (7,3) or (3,3,3). (B) V_λ CL-shellable ⟺ core ⪯ (14), (7,3)
or (3,3,2); (3,3,3,1^k) is shellable but neither CL- nor dual-CL-shellable. (C) adding a simple colour preserves
(in both directions) recursive atom orderings, and separately ordinary shellability. (D) one colour: n = 11..14
CL-shellable; dual CL for n ≤ 13 but not n = 14. (E) (7,3) both directions; (3,3,3) neither; V_(3,3,3) shellable by
an explicit shelling of 482,598 facets; not EL-shellable in either direction.

Check and try to break:
1. The proofs in (C), line by line: definition of RAO used (Björner–Wachs), both conditions for the constructed
   ordering on every interval of V_(μ,1) (pointed and fixed-block cases), the converse, and the separate argument
   for ordinary shellability (which shelling order of facets, why each new facet meets the previous ones in a pure
   codimension-one subcomplex). Test on V_(2,2,1), V_(3,2,1), V_(3,3,1) by building the claimed ordering and
   verifying it with your own RAO checker / shelling checker.
2. Heredity used: CL-shellability and shellability of a bounded poset pass to intervals (standard — give the
   reference and make sure "shellable order complex ⇒ every interval shellable" is used correctly: links of faces
   in a shellable complex are shellable; intervals are links).
3. Positive certificates: verify with your own code the RAOs for (14), (7,3), (3,3,2) (recursively on every upper
   interval, memoisation allowed) and the dual ones claimed; verify the (3,3,3) shelling(s) facet by facet
   (482,598 facets; a streaming check with a hash of ridges is fine).
4. Negative certificates: independently confirm that V_(3,3,3) has no RAO and no RCO (exhibit the smallest interval
   that already fails, and prove failure there by exhaustive search), that (14) has no RCO, and whatever is claimed
   about EL. Is "not CL-shellable" correctly deduced from "no RAO" (Björner–Wachs: CL-shellable ⟺ admits RAO)?
5. Consistency: a poset with an RAO is shellable hence CM; cross-check the lists against ANS-190.

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION / GAP / WRONG (counterexample). English Markdown,
summary table first. State that you are an AI system and that no human has checked the report.
