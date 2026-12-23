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
