# M6. Random signs and random polynomials (`RandomSigns.lean`, `RandomPolynomials.lean`)
**exists_signs_sum_le.** Average over all `ε : A → {1,-1}` (`Fintype.piFinset`, or `A → Bool`): `E exp(λΣε_av_a) = ∏ cosh(λv_a) ≤ exp(λ²V/2)` (`Real.cosh_le_exp_half_sq`, `Finset.prod_univ_sum`). So for some ε, `Σ_{w∈s} exp(λX_w) ≤ #s·exp(λ²V/2)`, and `λX_w ≤ log #s + λ²V/2` for every w. If V > 0 take `λ = √(2 log #s/V) > 0` (#s ≥ 2): `X_w ≤ √(2V log #s)`. If V = 0 all v_w = 0. If #s = 1 take `ε_a = -sign v(a)`; s empty: trivial. V ≥ 0 because s is nonempty.
**exists_norm_sub_exp_le.** z = e^{iθ}, θ ∈ [0, 2π); k = nearest integer to θG/2π, mod G; `|e^{iθ} - e^{iθ'}| ≤ |θ - θ'| ≤ π/G`.
**exists_signs_supNorm_le.** G = 35m; the net W = (G-th roots of unity)^n, `#W = G^n ≥ 2`. Apply the lemma to `v_w(α) = Re(c_α w^α)`, V = Σ|c_α|². Let Q = Σε_αc_αz^α, N = ‖Q‖ > 0, attained with `Q(z) = N` at a point z of the torus (`exists_torus_eval_eq_supNorm`, m ≥ 1). Let w ∈ W with `|z_i - w_i| ≤ δ = π/G`.
 `h(s) = Q(w + s(z-w))` is entire; for `|s| ≤ R = 1/(mδ) = 35/π` one has `|w_i + s(z_i-w_i)| ≤ 1 + 1/m`, so `|h(s)| ≤ (1+1/m)^m N ≤ eN` (`norm_eval_le_pow_mul_supNorm`). By Schwarz's lemma (`Complex.dist_le_div_mul_dist_of_mapsTo_ball` and variants) `|h(1) - h(0)| ≤ 2eN/R = 2eπN/35 < N/2`. So `Re Q(w) ≥ N/2`, and `N/2 ≤ √(2V n log G)`.
 (Coefficients of Q: the support of Q is that of P; ε is extended by 1 outside the support.)
**bohrRadius_pow_le.** P = (z_1+…+z_n)^m = Σ (m!/α!) z^α. Coefficients: `MvPolynomial.coeff_sum_X_pow_of_fintype`. `Σ m!/α! = n^m` (evaluate at (1,…,1)), `(m!/α!)² ≤ m!·m!/α!`. With the signs of the previous theorem and `sum_norm_coeff_mul_pow_le` for r = K_n: `K_n^m n^m ≤ ‖Q‖ ≤ 2√(2n log(35m) m! n^m)`.
**(9), right.** `x = log n`.
 - *2 ≤ n ≤ 148*: `K_n ≤ 1/3 ≤ 2√(x/n)`, i.e. `log n ≥ n/36`: `log n - n/36` is concave; at n = 2 it is 0.69 - 0.06 > 0; at n = 148, `log 148 > 4.99 > 4.12`. (Simple form: for 2 ≤ n ≤ 24, log n ≥ log 2 > 24/36; for 24 ≤ n ≤ 108, log n ≥ 3 since e³ < 21; for n ≤ 148, log n ≥ 4.2 when n ≥ 67 since e^{4.2} < 67.)
 - *n ≥ 149*: x > 5 (e⁵ < 148.42). m = ⌈x⌉ ≥ 6, m-1 < x ≤ m. Want `(K_n²n)^m ≤ (4x)^m`. From the previous estimate `K_n^{2m}n^{2m} ≤ 8n log(35m) m! n^m`, i.e. `(K_n²n)^m ≤ 8 n log(35m) m! ≤ 8e^m·m·m!` (n = e^x ≤ e^m, `log(35m) ≤ m` for m ≥ 6 because `210 < e⁶`). Claim `8 e^m m·m! ≤ (4(m-1))^m` for m ≥ 6:
   m = 6: 8·403.5·6·720 = 1.40·10⁷ ≤ 20⁶ = 6.4·10⁷. Step: the left side is multiplied by `e(m+1)²/m`, the right one by `4m(m/(m-1))^m ≥ 8m` (Bernoulli); `e(m+1)² ≤ 8m²` for m ≥ 6 (2.72·49 = 134 ≤ 288; (m+1)/m ≤ 7/6).
**(10)**: b(n) = K_n/√(log n/n) for n > 1, γ from Theorem 2.
**Optimality of Corollary 1** (`exists_choose_rpow_le_pow_mul_sidonConst`). Let `A = Finset.finsuppAntidiag univ m` in `Fin n →₀ ℕ`; `#A = D` by `Finset.card_finsuppAntidiag_nat_eq_choose`. Let `P = Σ_{α∈A} monomial α 1`; its support is `A` and it is `m`-homogeneous. Let `Q` be the polynomial of `exists_signs_supNorm_le`. Then `coeffSum Q = D` and `‖Q‖ ≤ 2√(2n log(35m) D)`,
so `D ≤ S(m,n)·2√(2n log(35m))·√D`, and `√D ≤ 2√(2n log(35m)) S(m,n)` (`D > 0`). By `Nat.pow_le_choose m (n+m-1)`, `n^m/m! ≤ D`, and by `Nat.factorial_le_pow`, `m! ≤ m^m`; so `(n/m)^m ≤ D` and `√(n/m) ≤ D^{1/(2m)}`.
Hence `D^{(m-1)/(2m)} √(n/m) ≤ D^{(m-1)/(2m)} D^{1/(2m)} = √D`, and `D^{(m-1)/(2m)} ≤ 2√(2m log(35m)) S(m,n) ≤ 2√70·m·S(m,n) ≤ 17·2^m S(m,n) ≤ 34^m S(m,n)`.
**exists_rpow_le_pow_mul_sidonConst.** `(n/m)^{(m-1)/2} = ((n/m)^m)^{(m-1)/(2m)} ≤ D^{(m-1)/(2m)} ≤ c^m S(m,n)`.
**Optimality of the exponent in (3)** (`exists_mul_supNorm_lt_of_lt`). With the same Q (coefficients ±1, D of them): `(Σ|a_α|^q)^{1/q} = D^{1/q}` and `‖Q‖ ≤ K√n √D`, `K = 2√(2 log(35m))`. If the statement is false for C (we may take C > 0), then for all n ≥ 1 `D^{1/q-1/2} ≤ CK√n`; as `1/q > (m+1)/(2m) ≥ 1/2` and `D ≥ (n/m)^m`, `(n/m)^{m(1/q-1/2)} ≤ CK√n` with `m(1/q-1/2) > 1/2`: false for n large (`tendsto_rpow_atTop`). For m = 1 this is P = Σ±z_i.

## Implementation notes
The Lean proofs follow this document. Differences and details:
* `exists_signs_sum_le` has no hypothesis `2 ≤ #s`.
* `exists_signs_supNorm_le` holds also for `n = 0`: the hypothesis `1 ≤ n` of the plan was removed.
* `log n ≥ n/36` for `n ≤ 148` is checked on the ranges `n ≤ 24`, `25–108` (`log n ≥ 3`), `109–148` (`2 log n ≥ 9`).
* The polynomial with all `D` coefficients of modulus one is the private lemma `exists_unimodular_supNorm_le`; it gives both `exists_choose_rpow_le_pow_mul_sidonConst` (`c = 34`) and `exists_mul_supNorm_lt_of_lt` (where `C` is replaced by `max C 1`; `m = 1` is not a separate case).
* The Schwarz-lemma step is the private lemma `exists_netPoint_supNorm_le` (`‖Q‖ ≤ 2 Re Q(w)` for a point `w` of the net); the facts on `Σε_αc_αz^α` (degree, support, moduli) are `signed_sum_monomial`.
* (9), right: the two ranges are the private lemmas `div_thirtySix_le_log` and `eight_mul_log_mul_factorial_le`.
