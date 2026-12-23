# M10. Theorem 3, lower estimate (`SidonLower.lean`)
The paper quotes [12, Section 2.1]. The proof here is the same idea (random signs on smooth numbers).
**`exists_signs_dirichletSup_le`.** If A is empty, a = 0. J = primes ≤ y, G = 4N², net W = J → Fin G; for ω ∈ W let χ_ω(p) = e^{2πiω_p/G}. Apply `exists_signs_sum_le` to the 4#W vectors `Re χ_ω, -Re χ_ω, Im χ_ω, -Im χ_ω` on A, V = #A: signs ε with `|Σε_nχ_ω(n)| ≤ |Re|+|Im| ≤ 2√(2#A log(4#W))`. (With |z|² = Re²+Im²: `≤ √2·√(2#A log(4#W)) = 2√(#A log(4#W))`.)
 For t ∈ ℝ choose ω with `|p^{-it} - χ_ω(p)| ≤ π/G` (p ∈ J). For n ≤ N y-smooth, `|n^{-it} - χ_ω(n)| ≤ Ω(n)π/G ≤ (log₂N)π/G` (products of unimodular numbers, `norm_prod_sub_prod_le_sum` of scratch rv3_misc; the lemma `norm_prod_sub_prod_le` of Tau Ceti is ultrametric, not for ℂ). Total error ≤ `#A log₂N π/(4N²) ≤ 1` (#A ≤ N, π log₂N ≤ 4N).
 `log(4#W) ≤ log 4 + y log(4N²) ≤ y(2 log 4 + 2 log N) ≤ y log N (2 + 2·1.262)`, since log N ≥ log 3 > log 4/1.262; so `2√(4.53)√(#A y log N) + 1 ≤ 4.26√(…) + √(…) ≤ 6√(#A y log N)`.
**`eventually_exists_dirichletSup_le_one`.** Let ℓ = log N, u = log ℓ, L = √(ℓu), `y = ⌈exp(L/√2)⌉`, δ ∈ (0,1/2) small, `z = y^{1-δ}`, X = x = N. j = least integer with `N ≤ y z^j`: `j ≤ (ℓ - log y)/((1-δ)log y) + 1 ≤ ℓ/((1-δ) log y) ≤ √2 √(ℓ/u)/(1-δ)`. K = ℓ/log z; `ρ = δ/(2K)`: `ρK = δ/2 ≤ Σ_{z<p≤y}1/p` (M8.2), ρ ≤ 1 for N large.
 `A = smoothWindow N y`: `#A ≥ (N/4)ρ^j`, and `log(1/ρ) = log(2K/δ) ≤ ½u + C_δ` (`K = ℓ/((1-δ)log y) ≤ √2√(ℓ/u)/(1-δ)`). So `log #A ≥ ℓ - log 4 - (√2/(1-δ))√(ℓ/u)(½u + C_δ) = ℓ - L/(√2(1-δ)) - o(L)`.
 Take a = (signs)/(6√(#A y log N)): `‖Q‖_∞ ≤ 1` and `Σ|a_n| = √#A/(6√(y log N)) ≥ exp(½(ℓ - L/(√2(1-δ)) - L/√2) - o(L)) ≥ √N exp(-(1/√2+ε)L)` for δ small and N large. (y ≤ 2exp(L/√2).) The coefficients are supported in (N/4, N] by the definition of `smoothWindow`.
**Lower estimate for S(N)**: `Σ|a_n| ≤ S(N)‖Q‖ ≤ S(N)`.
**Theorem 3.** L(N) > 0 for N ≥ 16 and S(N) > 0; define ε(N) by the formula, `ε(N) = (log(S(N)/√N))/L(N) + 1/√2`; both estimates give |ε(N)| ≤ ε eventually.
Additions: `‖cQ‖ = c‖Q‖` for c ≥ 0 by `Real.mul_iSup_of_nonneg`. `eventually_le_dirichletSidon` and `theorem3` are deduced in scratch rv3_interfaces.

## Implementation notes
* `exists_signs_dirichletSup_le`: `χ_ω(n)` is defined directly as `∏_{p≤y} root(ω_p)^{v_p(n)}`, without `exists_monoidWithZeroHom_apply_prime`. The sum of exponents is bounded by `n` (not by `log₂N`), so the error is `≤ N·N·π/(4N²) = π/4`. The norm must be estimated by `|z|² = Re² + Im²` (the bound `|z| ≤ |Re| + |Im|` of the first display above is too weak for the constant 6).
* `eventually_exists_dirichletSup_le_one`: `δ = min(1/2, ε/4)`; `√(ℓ/u)` is written `L/u`. The bound `j ≤ ℓ/((1-δ) log y)` needs only `log N ≥ 0` (`exists_le_mul_pow`). All the thresholds reduce to `u ≥ T` and `u ≤ min(1/4, ε²/4) ℓ`, using `u ≤ L`. The computations are the private lemmas `mul_log_div_le` and `lower_exponent_le`.

Quality pass:
* The choice of signs is the lemma `exists_signs_norm_sum_le` (any finite family of vectors with entries of modulus `≤ 1`: `|Σ_a ε_a χ_w(a)| ≤ 2√(#A log(4#W))`), and the net is `exists_norm_natCast_cpow_sub_prod_le`.
* The polynomials of R. de la Bretèche are built in the steps `eventually_lower_scale`, `log_ceil_exp_div_sqrt_two`, `le_log_card_smoothWindow`, `exists_dirichletSup_le_one_of_unimodular` and `sqrt_mul_exp_le_card_div`. That `y → ∞` follows from `tendsto_logScale_atTop`.
* `mul_log_div_le` no longer assumes `log y ≤ log N`.
