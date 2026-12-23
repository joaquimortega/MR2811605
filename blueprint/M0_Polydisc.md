# M0. Definitions and the norm on the polydisc (`Defs.lean`, `Polydisc.lean`)
All statements hold for a finite set σ of variables; use `Fintype.ofFinite` / `cases nonempty_fintype σ` inside the proofs.
1. **Boundedness**: `‖eval z P‖ ≤ Σ‖a_α‖` for `‖z i‖ ≤ 1` (`MvPolynomial.eval_eq'`, `norm_sum_le`, `Finset.prod_le_one`). So `supNorm P ≤ coeffSum P` (`ciSup_le`; the polydisc contains 0, instance `Nonempty`).
2. **Closed polydisc**: for `‖z i‖ ≤ 1` and `0 < r < 1`, `r z` is in the open polydisc; let `r → 1` (`MvPolynomial.continuous_eval`, `le_of_tendsto`).
3. **Maximum principle** (`supNorm_le_of_forall_torus`). Show, by induction on a finset S of variables: if `|P| ≤ M` at all z with `‖z i‖ ≤ 1` for i ∈ S and `‖z i‖ = 1` for i ∉ S, the same holds for `insert j S`. For fixed other coordinates `w ↦ eval (Function.update z j w) P`
   is an entire function of one variable (a polynomial; differentiability from `MvPolynomial.eval_eq'`, or `Function.update` with `differentiable_pi`), bounded by M on the unit circle, so on the closed disc: `Complex.norm_le_of_forall_mem_frontier_norm_le` with `U = ball 0 1`.
4. **Attained**: the torus `Set.pi univ (sphere 0 1)` is compact and nonempty: take a maximum point (`IsCompact.exists_isMaxOn`), and use 2, 3. If P is homogeneous of degree m ≥ 1 and `P(z) ≠ 0`, replace z by `λ z` with `λ^m = conj(P z)/|P z|`, `|λ| = 1` (an m-th root of a unimodular number: `IsAlgClosed.exists_pow_nat_eq`,
   its norm is 1). `eval (λ • z) P = λ^m eval z P`: `IsHomogeneous.eval₂`-type lemma or `eval_eq'`. If `supNorm P = 0` any point of the torus works.
5. **Projections** (`supNorm_weightedHomogeneousComponent_le`). Let `M > ` all weights `weight w α`, α ∈ support, and `M > c`; ζ a primitive M-th root of unity, `z_t = (ζ^{t w_i} z_i)_i`. Then `(1/M) Σ_{t<M} ζ^{-tc} P(z_t) = (P_c)(z)`, because `Σ_t ζ^{t(wt α - c)} = M` if `wt α = c`, else 0
   (`IsPrimitiveRoot.geom_sum_eq_zero`; |wt α − c| < M). All `z_t` have the same moduli. `homogeneousComponent m = weightedHomogeneousComponent 1 m` by definition.
6. **Parseval**: `eval (torusPoint x) P = Σ_α a_α mFourier α x` (`UnitAddTorus.mFourier`, `AddCircle.toCircle`, `fourier`), orthogonality `∫ mFourier n = if n = 0 then 1 else 0` (Tau Ceti `Analysis/Fourier/Kronecker.lean`, `integral_mFourier`). Expand `‖S‖² = S conj S`; the exponents α are distinct as integer vectors.
   The volume of the torus is 1 (probability measure), hence `Σ|a_α|² ≤ ‖P‖²`, `|a_α| ≤ ‖P‖` and `‖P‖ = 0 ↔ P = 0`.
7. `norm_eval_le_pow_mul_supNorm`: `P(z) = r^m P(z/r)`.
8. `card_support_le_choose`: the support is contained in `{α | |α| = m}`, whose cardinality is `binom(n+m-1, m)` (`Finset.finsuppAntidiag`, `Finset.card_finsuppAntidiag`…, `Sym.card_sym_eq_choose`, `Finsupp.toMultiset`; search for the shortest).

**Additions of the referee rv1** (where they differ from the text above, follow these).
- Item 1: in this Mathlib `Finset.prod_le_one` is the lemma for ordered monoids and has another signature; the needed one is `Finset.prod_le_one₀`.
   - Item 5: `IsPrimitiveRoot.geom_sum_eq_zero` is about ζ itself; here the ratio is `ζ^{wt α - c}`, which need not be primitive. Use: for a, c < M, a ≠ c, `x = (ζ^c)⁻¹ζ^a ≠ 1` by `IsPrimitiveRoot.pow_inj`, and `geom_sum_eq : Σ_{t<M} x^t = (x^M - 1)/(x - 1) = 0`. Take `M = P.support.sup (Finsupp.weight w) + c + 1`.
   - Item 6: use `TauCeti.UnitAddTorus.integral_mFourier` (import `TauCeti.Analysis.Fourier.Kronecker`). Mathlib's own lemmas on `mFourier` are for a file-local measure (`haarAddCircle`), so `orthonormal_mFourier` does not apply directly. There is no global instance that `volume` on `UnitAddCircle` is a probability measure:
     declare `instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩` (then the instance for the torus is found). This is needed also in M3, M4 and M6; put it once, as a public instance, in `Polydisc.lean`.
   - Item 8: `Finset.card_finsuppAntidiag` does not exist; the lemma is `Finset.card_finsuppAntidiag_nat_eq_choose`.
   - `exists_torus_eval_eq_supNorm`: `RCLike.exists_norm_eq_mul_self` gives the phase.

## Implementation notes
- The maximum principle is proved for arbitrary σ: only the variables `P.vars` matter, so the other coordinates of z are replaced by 1.
- The auxiliary lemmas do not need σ finite; `supNorm_eq_zero_iff` and `norm_coeff_le_supNorm` come after Parseval, from which they follow.
- `norm_torusPoint` and `continuous_torusPoint` are public.

Quality pass:
- The probability-measure instance of the circle is Tau Ceti's (`MeasureTheory/Measure/Haar/UnitAddTorus`), not one declared here.
- `norm_torusPoint` is used by the files of M3 and M4; `continuous_torusPoint` by `Polydisc.lean` and `Bayart.lean`.
- The passage from the open to the closed polydisc (item 2) is now `le_on_closure` with `closure_pi_set`, not a limit `r → 1`.
- The scaling `P(cz) = c^m P(z)` is Mathlib's `IsHomogeneous.eval_smul` (the private `eval_mul_of_isHomogeneous` is gone).
