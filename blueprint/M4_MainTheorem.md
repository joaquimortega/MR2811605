# M4. Theorem 1, Corollary 1 (`MainTheorem.lean`), and the multilinear inequality (`Multilinear.lean`)
**(14)** `sum_sqrt_sum_classCard_mul_le`, with degree m+1 (so the paper's m-1 is m here). Fix k and `a ∈ σ`; let `P_a(z) = B(z,…,z,e^{(a)},z,…,z)` (`e^{(a)}` in the place k) `= Σ_{i^k} b_i ∏ z_{i^k}`, an m-homogeneous polynomial in z. The coefficient of `P_a` at `α = indexExponent i'` is `|i'| b_{(i',a)}` (all i' of a class give the same b).
So `Σ_α |coeff|² = Σ_{i'} |i'|⁻¹ (|i'| |b_i|)² = Σ_{i'} |i'| |b_i|²` (`sum_support_eq_sum_index`). Lemma 2: `(Σ_{i'} |i'||b_i|²)^{1/2} ≤ (√2)^m ∫ |B(z,…,e^{(a)},…,z)| dμ(z)`. Sum over a and exchange with the integral: for each z in the torus choose `λ_a`, `|λ_a| = 1` (λ_a = 1 if the value is 0), with `λ_a B(z,…,e^{(a)},…,z) = |…|`, and
`τ(z) = Σ_a λ_a e^{(a)}`, a point of the torus; by linearity in the k-th entry `Σ_a |B(z,…,e^{(a)},…,z)| = B(z,…,τ(z),…,z) ≤ (1+1/m)^m ‖P‖` (`norm_polarForm_update_le` with m+1). No measurability of τ is needed: the estimate is pointwise and the left side is continuous. The torus has measure 1.
**Theorem 1** (`bohnenblustHille`). Write m = m'+1 when needed.
 1. `Σ_α |a_α|^p = Σ_i |i|⁻¹ |c_{[i]}|^p = Σ_i |i|^{-1/(m+1)} (|c_{[i]}|/|i|^{1/2})^p ≤ Σ_i (|c_{[i]}|/|i|^{1/2})^p`, since `p/2 = m/(m+1)` and `|i| ≥ 1`.
 2. Lemma 1 for the family `|c_{[i]}|/|i|^{1/2}`: the k-th factor is `Σ_a (Σ_{i_k=a} |c_{[i]}|²/|i|)^{1/2}`. By `|i| ≤ m|i^k|`: `1/|i| ≤ m|i^k|/|i|²`, so it is at most `√m Σ_a (Σ_{i_k=a} |i^k||b_i|²)^{1/2} ≤ √m (1+1/(m-1))^{m-1}(√2)^{m-1}‖P‖` by (14). The sum over `{i | i k = a}` is reindexed by `i = k.insertNth a i'`.
 3. The product of m equal bounds to the power 1/m.
`theorem1` is the case σ = Fin n.
**Sidon constants.** The set in the definition is closed, bounded below and nonempty (it contains `√D` by (8)), so its infimum belongs to it (`IsClosed.csInf_mem`). (8): Cauchy–Schwarz, `Σ|a_α| ≤ √(#supp) (Σ|a_α|²)^{1/2}`, with `card_support_le_choose` and `sum_sq_norm_coeff_le_supNorm_sq`.
`1 ≤ S(m,n)`: P = z_1^m. `S(1,n) = 1`: `Σ|a_i| = Σ a_i λ_i` for a point λ of the torus. Corollary 1: Hölder with exponents p and p' = 2m/(m-1): `Σ|a_α| ≤ (Σ|a_α|^p)^{1/p} (#supp)^{(m-1)/(2m)}` (`Real.inner_le_Lp_mul_Lq` with g = 1). (7): `D ≤ n^m` (monomials are images of indices), so `D^{(m-1)/(2m)} ≤ n^{(m-1)/2}`;
`(1+1/(m-1))^{m-1} ≤ e`, `√m ≤ 2^m`; m = 1 by `S(1,n) = 1`. A general form of `S(1)=1` for σ finite is used in M9: put it here as a lemma if convenient.
**Unconditional constant**: if `|||P|||₁ ≤ C‖P‖` then `‖Σε_αa_αz^α‖ ≤ Σ|a_α| ≤ C‖P‖`; conversely take `ε_α = conj(a_α)/|a_α|` and evaluate at `z = (1,…,1)`: `Σ|a_α| ≤ C‖P‖`. The two sets differ only by the condition `1 ≤ C`, and `1 ≤ S(m,n)` for n ≥ 1.
**Multilinear inequality.** Lemma 1 for b; for the k-th factor, `(Σ_{i_k=a}|b_i|²)^{1/2} ≤ (√2)^{m-1} ∫ |B(…, e^{(a)}, …)|` by Lemma 2 for the (m-1)-homogeneous polynomial in the variables `(l, x)`, l ≠ k, x ∈ σ, whose monomials `∏_{l≠k} z_{(l, i_l)}` are all different; then the same choice of phases, and `|B| ≤ M` on the closed polydiscs by continuity.
Littlewood: m = 2, `Fin 2 → σ ≃ σ × σ`.

**Additions of the referee rv1** (where they differ from the text above, follow these).
"D ≤ n^m … Corollary 1; m = 1 by S(1,n) = 1" leaves n = 1, m ≥ 2 uncovered, because `corollary1` assumes n > 1. *Fix*: with findings 1 and 3 there is nothing to do. Otherwise: for n = 1, `sidonConst_le_sqrt_choose` gives `S(m,1) ≤ √(binom(m,m)) = 1 ≤ C^m · 1`.
   Explicit constant: with m = k + 1, `(1+1/k)^k ≤ 3`, `√(k+1) ≤ 2^k`, `√2 ≤ 3/2`, so the product is `≤ 3·3^k ≤ 6^{k+1}`: C = 6. For `D ≤ n^m` use directly `MvPolynomial.card_support_le_pow_of_isHomogeneous` (Tau Ceti `RingTheory/MvPolynomial/Homogeneous/Basic`), so that the binomial coefficient does not appear.
   Order: the set in `isLeast_sidonConst` is nonempty by (8), which comes later in the file. Prove first, as a helper, `coeffSum P ≤ √(binom(n+m-1,m)) * supNorm P` for one polynomial. `IsClosed.csInf_mem` is not needed: if `supNorm P > 0`, `coeffSum P / supNorm P ≤ C` for all C of the set, so it is `≤ sInf` (`le_csInf`); if it is 0, P = 0.

## Implementation notes
- (14) holds for every m, including m = 0.
- Corollary 1 uses `Real.rpow_sum_le_const_mul_sum_rpow` for the Hölder step, and is proved for m ≥ 1 as a private lemma, which also gives `S(1,n) = 1`.
- (7) holds with C = 6, with `D ≤ n^m`; the case n = 1 needs no separate argument.
- That `S(m,n)` belongs to its defining set is shown by `le_csInf` applied to `coeffSum P / supNorm P`, not by closedness.
- (14) and the multilinear inequality both use `sum_sqrt_sum_sq_norm_coeff_le` (`Bayart.lean`) for the phases and the integral, and `blei_le_of_forall_sum_le` for the last step.
- In the multilinear inequality the polynomials in the variables `(l, x)` are the private `formSlice`, with the monomials given by `indexExponent` of `Polar.lean`; the bound on the closed polydiscs is `le_on_closure`.
