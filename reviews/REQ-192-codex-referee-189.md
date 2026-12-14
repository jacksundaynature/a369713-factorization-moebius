# REQ-192: Referee report on ANS-189 (injectivity of φ_* on top homology)

Answer file: `ANS-192-codex-referee-189.md`. Work folder: `research/codex/REQ-192` (write only there; do NOT reuse or
read the programs in `research/codex/REQ-189` — write independent ones).
No Lean. Do not use `pgrep`; if `nice` is refused run without it. Other jobs run at the same time: keep each run
under ~15 minutes and under 4 GB. Do not fetch MathOverflow or Stack Exchange pages.

You are an adversarial referee. Read `research/reviews/ANS-189-codex-phi-injective.md`, and its inputs
`ANS-186-codex-doubling-simple-colour.md` (objects X, Y, Z, K; critical coordinates; transfer) and
`ANS-187-codex-referee-185-186.md` (what was accepted, with corrections).

Check, and try hard to break:
1. Equation (1): is "a top cycle of X is determined by its coefficients on the critical chains c_w, with
   a = Σ [c_w]a · z_w" really what ANS-186 proves and ANS-187 accepts (integrally, for every μ, with the same
   indexing set W and the same chains c_w)? Any mismatch of conventions (which mark the growing block contains,
   words containing y vs x)?
2. The unique-lift lemma (2): every lift of q_w = p(c_w) is c_w or τc_w. Test exhaustively by computer for all μ
   with |μ| ≤ 6 (more if cheap). Is the orbit cell [c_w] really the only cell of Y over q_w, and are the q_w distinct?
3. Step (5): [c_w](Tu) = s_w · (coefficient of the orbit of c_w in u) = s_w · [q_w](φ_# u). Orientation/sign
   conventions for cells of Y = X/C_2 when τ fixes a simplex; is C_*(Y) as used the right cellular complex and is
   T a chain map with π_# T = 2?
4. The conclusion Tu = 0 ⇒ 2u = 0 ⇒ u = 0, and H_d(K;Z) = 0.
5. §2 (left inverse R, matrix M = D(I + A)) and §3 (N_+ = (N + t)/2; formulas (15)–(17) for μ = (a); nonnegativity
   of the coefficients of (17)). Recompute h_a = |ν(a,2)| − N_+((a)) for a ≤ 60 from the stated generating functions.
6. Independent exact computation: for every μ with |μ| ≤ 5 (and |μ| = 6 where feasible), build X, Y, Z from scratch,
   compute rank of φ_* on rational top homology (exact or modular lower bound + upper bound N_+), and compare.

Verdict per claim: ESTABLISHED / ESTABLISHED WITH CORRECTION (state it) / GAP (state it) / WRONG (counterexample).
English Markdown, summary table first. State that you are an AI system and that no human has checked the report.
