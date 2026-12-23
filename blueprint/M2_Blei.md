# M2. Blei's inequality (`Blei.lean`), Lemma 1
The paper quotes [3, Lemma 5.3]. Proof by induction on m, with p_m = 2m/(m+1). Work with a nonnegative family `c : (Fin m → ι) → ℝ`.
**m = 1**: p = 1, exponent (m+1)/(2m) = 1; `Σ_i c_i ≤ Σ_a (Σ_{i 0 = a} c_i²)^{1/2}`, an equality since each inner sum has one term.
**m-1 → m**, m ≥ 2. Separate the last index: `i = (i', j)` (`Fin.snoc i' j`, `Fin.snocEquiv`/`Fin.consEquiv`; `Fin.cons` with the first index is equally good). For fixed j put `c^j = c(·, j)`,
`A_{k,j} = Σ_{a} (Σ_{i' : i'_k = a} |c_{i' j}|²)^{1/2}` (k < m), `Y_j = (Σ_{i'} |c_{i' j}|²)^{1/2}`.
1. *Interpolation* (Hölder): `Σ_{i'} |c^j|^{p_m} = Σ |c^j|^{p_m θ₁}|c^j|^{p_m θ₂}`, with `1/p_m = (1-θ)/p_{m-1} + θ/2`, θ = 1/m: check `(1 - 1/m)·m/(2(m-1)) + 1/(2m) = 1/2 + 1/(2m) = (m+1)/(2m)`. ✓ So `‖c^j‖_{p_m} ≤ ‖c^j‖_{p_{m-1}}^{(m-1)/m} ‖c^j‖_2^{1/m}`.
   In powers: `Σ|c^j|^{p_m} ≤ (Σ|c^j|^{p_{m-1}})^{u} (Σ|c^j|²)^{v}`, with u + v = 1, `u p_{m-1} + 2 v = p_m`: `v = 1/(m+1)`, `u = m/(m+1)`: `m/(m+1)·2(m-1)/m + 2/(m+1) = 2m/(m+1)` ✓. (`Real.inner_le_Lp_mul_Lq_of_nonneg` or `Finset.inner_mul_le_norm_mul_norm`; weights `Real.rpow_add`.)
2. *Induction*: `(Σ|c^j|^{p_{m-1}})^{m/(2(m-1))} ≤ ∏_{k<m} A_{k,j}^{1/(m-1)}`, that is `Σ|c^j|^{p_{m-1}} ≤ ∏_{k<m} A_{k,j}^{2/m}`. With 1: `Σ_{i'}|c_{i'j}|^{p_m} ≤ ∏_{k<m} A_{k,j}^{2/(m+1)} · Y_j^{2/(m+1)}`.
3. *Hölder in j* with m factors: `∏_{k<m}(A_{k,j}²)^{1/(m+1)} · Y_j^{2/(m+1)}`; the exponents `(m-1)·1/(m+1) + 2/(m+1) = 1`. So the sum over j is at most `∏_{k<m}(Σ_j A_{k,j}²)^{1/(m+1)} · (Σ_j Y_j)^{2/(m+1)}` (`Real.inner_le_…`; Mathlib has `Finset.inner_le_nnorm_mul_nnorm`-type and the generalized
   `NNReal.prod_sum_rpow…`/`Real.geom_mean_le_arith_mean`; see `MeasureTheory.lintegral_prod_norm_pow_le` with the counting measure, in `Mathlib/MeasureTheory/Integral/MeanInequalities.lean`, or prove it by normalizing and weighted AM–GM `Real.geom_mean_le_arith_mean_weighted`).
4. *Minkowski*: `(Σ_j A_{k,j}²)^{1/2} = (Σ_j (Σ_a x_{a,j})²)^{1/2} ≤ Σ_a (Σ_j x_{a,j}²)^{1/2}`, `x_{a,j} = (Σ_{i'_k = a}|c_{i'j}|²)^{1/2}` (triangle inequality in `EuclideanSpace`, or `Real.Lp_add_le`); and `Σ_j x_{a,j}² = Σ_{i : i_k = a}|c_i|²`. So it is ≤ B_k := the k-th factor of the lemma. For the last index `Σ_j Y_j = B_m`.
5. Raise to `(m+1)/(2m)`: `∏_{k<m} B_k^{2/(m+1)·(m+1)/(2m)} · B_m^{1/m} = ∏_k B_k^{1/m}` ✓.
All families are nonnegative; `Real.rpow` identities need only `0 ≤`.

**Additions of the referee rv1** (where they differ from the text above, follow these).
I checked the arithmetic in detail: `u p_{m-1} + 2v = p_m` and `u + v = 1` with `u = m/(m+1)`, `v = 1/(m+1)`; `∏ A^{2/m}` to the power u is `∏ A^{2/(m+1)}`; weights in step 3 `(m-1)/(m+1) + 2/(m+1) = 1`; step 5 `2/(m+1) · (m+1)/(2m) = 1/m`. All right, and formalized.
   `Finset.inner_mul_le_norm_mul_norm`, `Finset.inner_le_nnorm_mul_nnorm`, `NNReal.prod_sum_rpow…` do not exist. `ENNReal.lintegral_prod_norm_pow_le` does, but it is quicker to prove
   `∑ j, ∏ i, f i j ^ w i ≤ ∏ i, (∑ j, f i j) ^ w i` (f ≥ 0, w_i > 0, Σ w_i = 1): if some `F_i = Σ_j f_ij = 0` both sides are ≥ 0 and the left one is 0; otherwise `Real.geom_mean_le_arith_mean_weighted` for `f_ij/F_i`, multiplied by `∏ F_i^{w_i}`, and sum over j. The same lemma with two factors gives step 1.
   Prove first the power form `Σ c^{2m/(m+1)} ≤ ∏_k B_k^{2/(m+1)}` by induction, and take the root once at the end. `scratch/BleiProof.lean`.

## Implementation notes
- The index split off in the induction is the first one (`Fin.cons`), not the last.
- Both Hölder steps are one lemma, `∑_j ∏_i f_ij^{w_i} ≤ ∏_i (∑_j f_ij)^{w_i}` with `∑ w_i = 1`, proved by weighted AM–GM.
- Lemma 1 holds also for m = 0, so there is no hypothesis on m.
- `sum_insertNth` (separation of the k-th index in a sum) and `sum_filter_apply_eq` (the sum over the indices with `i_k = a`) are public in `Blei.lean`, which both users in M4 import.
- The induction is split into the interpolation step (`sum_rpow_le_interpolate`), the bound for a fixed first index (`sum_rpow_le_of_blei`) and Minkowski (`sum_sq_factor_le`).
- `blei_le_of_forall_sum_le` is the form used in M4: if all `m ≥ 1` factors are at most `K`, so is the left side.
