# M11. Lemma 4 (`PartialSums.lean`)
The paper quotes [1, Lemma 1.1] (proved there with Perron's formula). The proof here is a convolution on vertical lines; no contour integral.
**Kernel** `k(x) = (cos ax - cos bx)/(π(b-a)x²)`. `|cos ax - cos bx| = 2|sin((a+b)x/2) sin((b-a)x/2)| ≤ min((b²-a²)x²/2, (b-a)|x|, 2)`.
 On |x| ≤ 1/b use the first bound, on 1/b ≤ |x| ≤ 1/(b-a) the second, for |x| ≥ 1/(b-a) the third: `∫|k| ≤ (2/π)[(a+b)/(2b) + log(b/(b-a)) + 2]`. k is measurable (continuous outside 0) and even.
**Fourier transform.** `T(ξ) = 1` for |ξ| ≤ a, `(b-|ξ|)/(b-a)` for a ≤ |ξ| ≤ b, 0 for |ξ| ≥ b: continuous, compact support. `∫T(ξ)e^{ixξ}dξ = 2∫_0^b T(ξ)cos(xξ)dξ = 2(cos ax - cos bx)/((b-a)x²) = 2πk(x)` (integration by parts, x ≠ 0; T is even). Fourier inversion (`Continuous.fourierInv_fourier_eq` / `MeasureTheory.Integrable.fourierInv_fourier_eq`, T continuous, integrable, with integrable transform)
 gives `∫k(x)e^{-ixξ}dx = T(ξ)`. Mind the normalization `e^{-2πixξ}` in Mathlib: substitute x = 2πt (`integral_comp_mul_left`). Alternative for T: T = (1/(b-a))∫_a^b 1_{[-u,u]}du.
**Absolute convergence** (`exists_summable`): if the partial sums converge at a real s_0 = σ_0+1 > … then `a_n n^{-s_0} → 0` is bounded by M, so `|a_n n^{-s}| ≤ M n^{-(Re s - s_0)}`, summable if Re s ≥ s_0+2; the sum is the limit of the partial sums, f(s). Take σ_1 = max(s_0+2, 1).
**Identity** (`dirichletPoly_eq_integral`), a = log N, b = log(N+1) (N ≥ 1, a ≥ 0). For Re s ≥ σ_1: `∫k(x)f(s+ix)dx = Σ_n a_n n^{-s}∫k(x)e^{-ix log n}dx` (sum and integral exchanged: `hasSum_integral_of_summable_norm`, `|a_nn^{-s}|` summable, k integrable) `= Σ_{n≤N}a_nn^{-s}`, since `T(log n) = 1` for n ≤ N, 0 for n ≥ N+1.
 Both sides are holomorphic in Re s > 0: the right one because f is bounded and holomorphic (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, |f'| ≤ M/ρ by Cauchy's estimate on discs of radius ρ = Re s/2; or `DifferentiableOn` through Morera/`differentiableOn_integral…`). The half-plane is convex, so preconnected: identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).
**Lemma 4.** For σ > 0: `|Σ_{n≤N}a_nn^{-(σ+it)}| ≤ ‖k‖_1 ‖f‖`; σ → 0⁺ (continuity). `b/(b-a) = log(N+1)/log(1+1/N) ≤ (N+1)log(N+1)` (log(1+1/N) ≥ 1/(N+1)), so `‖k‖_1 ≤ (2/π)(3 + 2 log(N+1)) ≤ C log N` for N ≥ 2.
**Holomorphy of `F(s) = ∫k(x)f(s+ix)dx`, complete argument.** Let `|f| ≤ M`, `Re s₀ > 0`, `ρ = Re s₀/2`. Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `ball s₀ ρ` with `F' s x = k(x) f'(s+ix)`.
For s in this ball Re(s+ix) > ρ, so the closed disc of centre s+ix and radius ρ/2 is in the half-plane, and Cauchy's estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `Analysis/Complex/Liouville.lean`) gives `|f'(s+ix)| ≤ 2M/ρ`; the bound `(2M/ρ)|k(x)|` is integrable. `x ↦ f(s+ix)` and `x ↦ f'(s+ix)` are continuous (f and f' are holomorphic in the open half-plane), so the measurability is clear, and `k·f(s₀+i·)` is integrable since f is bounded.
Then `DifferentiableOn.analyticOnNhd` for both sides, equality on the open set Re s > σ₁, and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` with `(convex_halfSpace_re_gt 0).isPreconnected`.
Library names: sum and integral are exchanged with `MeasureTheory.hasSum_integral_of_summable_integral_norm`; the kernel (integrability for all a, b; L¹ bound; transform) is proved in scratch rv3_kernel, rv3_L1, rv3_fourier.

## Implementation notes
- The Fourier transform of the kernel is computed for all frequencies at once (`integral_trapezoidKernel_mul_exp`): the transform of the trapezoid is computed directly and the inversion theorem gives the transform of the kernel; the two public lemmas are the values `1` and `0`.
- The holomorphy of the convolution is `differentiableOn_integral_mul_vertical`; the identity far to the right is `dirichletPoly_eq_integral_of_summable`, and the identity theorem extends it to `Re s > 0`.

Quality pass:
- The L¹ bound is split into the three ranges (`integral_abs_trapezoidKernel_Ioc_zero_le`, `..._Ioc_le`, `..._Ioi_le`); the middle bound `|cos ax - cos bx| ≤ (b-a)x` is `Real.abs_cos_sub_cos_le`.
- In `integral_exp_mul_trap` only the right slope is computed (`integral_exp_mul_trap_slope`); the left one is the right one for `-c`, the trapezoid being even.
- `dirichletPoly_eq_sum_range` and `differentiable_dirichletPoly` are public (used in `Corollary2.lean`).
