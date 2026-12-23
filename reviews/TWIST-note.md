# The twist statement (coordinating instance, 2026-12-23; computed, not proved)

t unprotected, core c³xe, P0=[W0,y0], E: Δ×P0→P, E(d,z) = value of d ⊎ z. For σ ∈ Aut(Δ)=S₃ (permuting the outer atoms) define
τ_σ(E(d,z)) = E(σd,z), and τ_σ = identity off the image of E.

**Observation T (computed, twist.py).** For every unprotected t in ranks 5 and 6 and every outer atom b, the following agree:
(i) b lies in the orbit of m(t) under Aut(P)_t; (ii) for some σ with σ(m)=b, τ_σ is well defined and is an automorphism of P.
Pairs (t,b), b=m included: rank 5: 437 yes, 268 no (235 t); rank 6: 25,004 yes, 31,183 no (18,729 t). No exception.
**Observation T′.** Whenever τ_σ is an automorphism with σ(m)≠m, it fixes every other Δ element s of P and its mark m(s)
(1 pair in rank 5, 93 in rank 6; no exception).

**Consequence.** Suppose (TW): for every isomorphism β: P→P′ of presentations and every unprotected t whose mark is moved, with
b = β⁻¹(m′(βt)), some τ_σ with σ(m)=b is an automorphism of P. With T′, replacing β by β∘τ_σ corrects t and changes no other
mark equation, so induction on the number of moved marks gives (A), in every rank.

## Letter comparison (coordinating instance, 2026-12-23; sketch, not checked)

ANS-337 proves T′ in every rank and (TW) ⇒ (A). A route to (TW): BL lifts every β-admissible realization R to R′, and (additivity of the
lift, where available) comes from a bijection of letters λ_R: R → R′ mapping groups to groups. Different branches may use different λ.
On the branch B={cc,cxe}⊎R0 with b=β⁻¹(m′)=⟨ce⟩ or ⟨cx⟩, the letter c of cxe goes to an outer letter of the core of t′, while the pair cc
goes to c′c′. Since all R′ have the same content W′ and the same multiset of sums y′, comparing λ_B with λ_S for a side realization S
gives linear equations in the values of W′.

Example (ANS-337, 6.2): R_B={cc,cxe,xU,eV}, S={cxe,xe,cU,cV}. If the mark moved, {xe,xe} would go to {c′x′,c′x′} (choice of names).
Then R_B′={c′c′,c′x′e′,pU′,qV′}, content of S′ needs a second x′, so {p,q}={x′,q}, and S′={c′x′e′,c′x′} plus two groups made of c′,q,U′,V′.
Case p=x′: the sums {x′+U′, q+V′} (R_B′) must equal {c′+U′, q+V′} or {q+U′, c′+V′} (S′). Here 3c′-type entries cancel only if the sum of
c′x′ equals 2c′, already impossible for x′≠c′; if the entries of y′ are matched differently, the same comparison has to be made in full.
So the arithmetic of one global W′ does exclude the artificial mark that all proper lower intervals allow.

**Correction (ANS-338).** The example computation above has a gap: the sum equations have a consistent cyclic solution
(Q+u=2C, X+u=C+v, Q+v=C+X), realized by an explicit P′. The contradiction comes from one more step: the solution forces an additional safe
realization H′ of P′, and inverse BL pulls it back to a realization of P that contains two literal members of sum 2c, which is
impossible. ANS-338 proves in this way that the mark is rigid for square-free arms U, V with |U|,|V| ≥ 2 (every rank ≥ 7).
Also: lifts need not come from letter bijections on every branch (ANS-338, Section 2).

## Two-sided swap (coordinating instance, 2026-12-23; idea, not checked)

The only relation of the core is x+e=2c, i.e. the atoms k=⟨cc⟩ and m=⟨xe⟩ have equal sums. Hence in P: if a realization has classes
G ⊇ xe and G₁ ⊇ cc (disjoint), then exchanging xe and cc between them gives a realization (when G=G₁ nothing changes). Call this (k m).
In P′ the same holds for k′ and m′. If β moves the mark, m′=β(b), so inverse BL turns the P′-exchange into an exchange (k b) between the
corresponding admissible families of P. Neither exchange is an automorphism, but the composite (k m)(k b)(k m) acts as (m b), which is the
twist. Question: on D_β (or on its quotient), are the exchanges defined often enough for the composite to be everywhere defined and equal
to τ_σ? Where a composite is undefined, U2/U3 for t or for t′ should be violated.

## Reduction of (TW) to two conditions (coordinating instance, 2026-12-23; computed, side9.py)

ANS-340 proves: the transposition twist (m b) is an automorphism ⇔ (M) every fibre of E is monochromatic for the labels
L_m={m,km}, L_b={b,kb}, L_0=rest, and side-cover transport holds. A stronger sufficient condition is
(9) q(↓R) ∩ U_t = ∅ for every side realization R, where U_t = E({m,km,b,kb} × P0).

**Observation S (computed).** For every unprotected t and outer atom b ≠ m:  b ∈ Aut(P)_t·m  ⇔  (M) and (9).
Rank 5: 470 pairs, rank 6: 37,458 pairs (all 18,729 t), no exception. (M) alone and (9) alone are both insufficient; (9) restricted to
the atoms m, b (z = top of P0) is insufficient (about 8,900 rank-6 pairs differ).
Hence (TW′) ⇒ (TW), where (TW′): for every presentation isomorphism β moving the mark of t to b, (M) and (9) hold for (m b).
[Corrected 2026-12-23 after diag-theory and ANS-341 1.3: only this direction is proved; the converse needs "twist automorphism ⇒ (9)", unproved.]
By equivariance, (M) is transported by β; for (9), BL transports only the β-admissible side realizations.
