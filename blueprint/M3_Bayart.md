# M3. Bayart's inequality (`Bayart.lean`), Lemma 2
The paper quotes [2, Th. 9] (through [10]) and indicates a second proof: [19], [26], [24]. We formalize the second one.
**Step A (one variable)**: `(Σ|a_k|²/(k+1))^{1/2} ≤ (1/2π)∫|p(e^{iθ})|dθ` for a polynomial p. If p = 0 it is trivial.
 - Let `a_1, …, a_s` be the roots of p in the *open* unit disc (with multiplicity), `p = q ∏ (z - a_i)`, and `F = q ∏ (1 - conj(a_i) z)`, `B = ∏ (z - a_i)/(1 - conj(a_i) z)`. F is a polynomial without zeros in the open disc, `p = B F` there, `|F| = |p|` on the unit circle, `|B| ≤ 1` in the closed disc.
   Zeros of p on the unit circle stay zeros of F: only the open disc is used.
 - F has a holomorphic square root h in the open disc (Tau Ceti `Analysis/Complex/BranchLogRoot.lean`, `exists_differentiableOn_pow_eq`, or a primitive of F'/F: `DifferentiableOn.isExactOn_ball`). Let `g = B h`. Then `p = g h` in the disc, `|g|², |h|² ≤ |F|` there.
 - Let `g = Σ g_k z^k`, `h = Σ h_k z^k` (`hasSum_taylorSeries_on_ball`, `cauchyPowerSeries`). For 0 < r < 1, `Σ_{k≤M}|g_k|² r^{2k} ≤ (1/2π)∫|g(re^{iθ})|²dθ ≤ A(r) := (1/2π)∫|F(re^{iθ})|dθ`, and the same for h (Bessel/Parseval on the circle of radius r; the `k`-th Taylor coefficient is a Fourier coefficient: Cauchy's formula).
 - `a_k = Σ_{i+j=k} g_i h_j`, so `|a_k|² ≤ (k+1) Σ_{i+j=k}|g_i|²|h_j|²` (Cauchy–Schwarz). Hence `Σ_k |a_k|² r^{2k}/(k+1) ≤ (Σ_i|g_i|²r^{2i})(Σ_j|h_j|²r^{2j}) ≤ A(r)²`, sums over i, j ≤ deg p.
 - r → 1: `A(r) → A(1) = (1/2π)∫|p|` (F is continuous; `circleAverage` continuous in r, uniform continuity on the closed disc).
 An alternative is to look first for these facts in `AnalysisToolkit/CirclePolynomials/*` (INDEX.md) and in Mathlib's `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
**Step B (one variable, contraction)**: `k + 1 ≤ 2^k`, so `(Σ|a_k|² 2^{-k})^{1/2} ≤ ‖p‖_1`. Translate the circle average to an integral over `UnitAddCircle` (`AddCircle.integral_haarAddCircle_comp_toCircle` of Tau Ceti `MeasureTheory/Integral/Circle/Haar`, `circleAverage` lemmas of the toolkit).
**Step C (iteration)** `sqrt_sum_sq_norm_coeff_div_two_pow_le`. Induction on the number of variables, for σ = Fin n (then transport by `Fintype.equivFin`: `MvPolynomial.rename`, and the measure-preserving reindexing of the torus). For P in n+1 variables write `P(w, z') = Σ_k w^k P_k(z')` (`MvPolynomial.finSuccEquiv`, or finite families of coefficients
   indexed by `(k, α')`; the family version avoids polynomial algebra: state the claim for `Σ_{α∈S} c_α z^α`, S a finset of `Fin n → ℕ`).
   With `N(P)² = Σ|a_α|²2^{-|α|}`: `N(P)² = Σ_{α'} 2^{-|α'|} Σ_k 2^{-k}|a_{k,α'}|² ≤ Σ_{α'} (∫_w |2^{-|α'|/2} Σ_k a_{k,α'} w^k| dw)²` (Step B for each α') `≤ (∫_w (Σ_{α'} 2^{-|α'|} |Σ_k a_{k,α'} w^k|²)^{1/2} dw)²` (Minkowski: the norm of an integral in `EuclideanSpace` is at most the integral of the norm;
   or Tau Ceti `MinkowskiIntegral.sum_Lp_lintegral_le`) `= (∫_w N(P(w,·)) dw)² ≤ (∫_w ∫_{z'} |P(w,z')|)²` (induction for each fixed w), and Fubini (`MeasureTheory.volume_preserving_piFinSuccAbove`, `integral_prod`; everything is continuous on a compact space).
**Lemma 2**: for m-homogeneous P all α in the support have degree m, so the left side of Step C is `2^{-m/2}(Σ|a_α|²)^{1/2}`; multiply by `(√2)^m`.

**Additions of the referee rv1** (where they differ from the text above, follow these).
The argument is right, but these steps are not explained and each is work for an implementer: that a disc is `IsSimplyConnected`; `a_k = Σ g_i h_j` for Taylor coefficients of non-polynomial functions; Bessel's inequality on the circle of radius r. A complete proof without any of them, formalized in `scratch/HardyLittlewood.lean`:
   - *Factorization, one root at a time.* Say that p *has a factorization* if there are a polynomial F and functions g, h holomorphic in 𝔻 with `p = g h`, `|g|² ≤ |F|`, `|h|² ≤ |F|` in 𝔻 and `|F| = |p|` on the circle. If p and q have one, so has pq (multiply everything). A constant c has one: `F = c`, `g = h = c^{1/2}`.
     `z - a` with |a| < 1: `F = 1 - āz`, `h = (1 - āz)^{1/2}`, `g = (z-a)/(1-āz) · h`; from `|1-āz|² - |z-a|² = (1-|a|²)(1-|z|²)` one gets `|g| ≤ |h|` in 𝔻 and `|F| = |z-a|` on the circle.
     `z - a` with |a| ≥ 1: `F = z - a`, `g = h = (-a)^{1/2}(1 - z/a)^{1/2}`. The roots are principal branches (`Complex.cpow`, exponent 1/2), holomorphic because `Re(1 - dz) > 0` for |d| ≤ 1, |z| < 1 (`DifferentiableAt.cpow_const`).
     Now `p = c ∏(z - a_i)` (`(IsAlgClosed.splits p).eq_prod_roots`) and induction on the multiset of roots.
   - *Polynomials G, H.* `|(GH)_k|² ≤ (k+1) Σ_{i+j=k}|G_i|²|H_j|²`, hence `Σ_{k<N}|(GH)_k|²/(k+1) ≤ (avg|G|²)(avg|H|²)` on the unit circle, by `Polynomial.sum_sq_norm_coeff_eq_circleAverage`.
   - *Fixed r < 1.* The functions `g(rz)`, `h(rz)` are uniform limits on the closed unit disc of polynomials `G_n`, `H_n` (`DifferentiableOn.hasFPowerSeriesOnBall`, `HasFPowerSeriesOnBall.tendstoUniformlyOn`), with error δ_n = 1/(n+1). If `|g|, |h| ≤ K` on 𝔻 (F is bounded), then
     `avg|G_n|² ≤ avg|F(r·)| + δ_n(2K+1)`, the same for H_n, and `|p(rz) - G_nH_n(z)| ≤ δ_n(2K+1)`, so the coefficients of `G_nH_n` tend to `p_k r^k` (a coefficient is at most the maximum on the circle). The limit n → ∞ gives `Σ_k |p_k r^k|²/(k+1) ≤ (avg_{|z|=r}|F|)²`.
   - *r → 1*: the left side is a polynomial in r, and `r ↦ circleAverage |F| 0 r` is continuous (`Real.Continuous.circleAverage`). Finally `avg_{|z|=1}|F| = avg_{|z|=1}|p|` (`Real.circleAverage_congr_sphere`).

   Step B and step C are right. For C the form that works well is for families `c : (Fin n → Fin N) → ℂ` (sums over a finite type, `Fin.consEquiv`), Minkowski as `norm_integral_le_integral_norm` in `EuclideanSpace ℝ (Fin n → Fin N)`, Fubini with `volume_preserving_piFinSuccAbove`, and transport with `volume_measurePreserving_piCongrLeft`: `scratch/BayartProof.lean`.

## Implementation notes
* The written proof is followed in the form of the referee additions above. Step A is in `HardyLittlewood.lean`: factorization root by root with principal square roots, and
  polynomial approximation at a fixed `r < 1` instead of Taylor coefficients and Bessel's inequality.
* `HardyLittlewood.lean` exports one statement, `sum_sq_norm_coeff_div_le_circleAverage_sq` (the first `N` coefficients, both sides squared). The frozen
  `sqrt_sum_sq_norm_coeff_div_le_circleAverage` in `Bayart.lean` is deduced from it, and Step B uses it directly.
* Step C is proved for families of coefficients `(Fin n → Fin N) → ℂ` (private `contraction`) and then transported to `MvPolynomial σ ℂ` along `Fintype.equivFin σ`.
* At fixed `r < 1` the two estimates are `circleAverage_sq_le` and `norm_coeff_mul_sub_le`.
* `sum_sqrt_sum_sq_norm_coeff_le` (Lemma 2 for a finite family of `m`-homogeneous `Q_a` with `|∑ λ_a Q_a| ≤ M` on the torus for unimodular `λ`) contains the choice of phases and the
  exchange of sum and integral that M4 uses twice.
