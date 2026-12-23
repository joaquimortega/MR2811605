# M9. Theorem 3, upper estimate (`SidonUpper.lean`)
The paper refers to [12, Section 2.2], with Theorem 1 in place of [12, Lemme 2.4]. That paper is not in the folder; the following proof uses the same method (Konyagin–Queffélec: `n = kl`, small and large primes) and was written for this formalization.
**`sum_norm_rough_le`.** Let R = {l ≤ N/k : Ω(l) = m, all prime factors > w}. J = {primes p, w < p ≤ N}. `P = Σ_{l∈R} a_{kl} ∏_{p∈J} X_p^{v_p(l)}`, m-homogeneous in `MvPolynomial J ℂ`; the monomials are different for different l, so `Σ|coeff|^p = Σ_l|a_{kl}|^p`.
 *‖P‖ ≤ ‖Q‖_∞*: at a point z of the closed polydisc let χ(p) = z_p for p ∈ J, χ(p) = 1 for the other primes. By `norm_sum_filter_forall_mul_le_dirichletSup` with the conditions `v_p(n) = v_p(k)` for the primes p ≤ w, and `Σ_{p>w}v_p(n) = m` (completely additive), `|Σ_{n≤N, conditions}a_nχ(n)| ≤ ‖Q‖`; the n are exactly the kl, l ∈ R, and χ(kl) = χ(l) = z^{l}.
 *m ≥ 2*: Theorem 1 (`bohnenblustHille`) and Hölder: `Σ_l|a_{kl}| ≤ (Σ|a_{kl}|^p)^{1/p} (#R)^{(m-1)/(2m)}`; `(1+1/(m-1))^{m-1} ≤ e`. *m = 1*: P is linear, `Σ|a_{kl}| ≤ ‖P‖` (choose phases); `D^0 = 1`.
**The estimate.** Let 0 < η < 1/2 small, `w = ⌊(log N)^{1/2-η}⌋`, `S = Σ_{p≤N}1/p ≤ C(1+log log N)`. Every n ≤ N is n = kl uniquely, k with prime factors ≤ w, l with prime factors > w, m = Ω(l) ≤ log₂N. By `card_rough_le` (applied to N/k ≤ N) `D = N(2/w)^m e^{wS}`:
 `Σ|a_n| ≤ Σ_k Σ_{0≤m≤log₂N} (…)`, number of k ≤ (1+log₂N)^w.
 *m = 0*: the term is |a_k| ≤ ‖Q‖. *m ≥ 1*: `log(term/‖Q‖) ≤ 1 + m + ((m-1)/(2m))(log N - m log(w/2) + wS) ≤ 1 + m + ½log N - (log N)/(2m) - ((m-1)/2)log(w/2) + wS`. (√m(√2)^m ≤ e^m. `√m·2^{m/2} ≤ e^m` ✓.)
 For N large, `log(w/2) ≥ (1/2-2η)log log N` and `2 ≤ η log log N`: `m + 1 - ((m-1)/2) log(w/2) ≤ -(m/2)(1/2-3η)log log N + log log N + 1`. AM–GM: `(log N)/(2m) + (m/2)(1/2-3η)log log N ≥ √((1/2-3η) log N log log N) = √(1/2-3η) L(N)`.
 So each term is ≤ `√N exp(-√(1/2-3η)L(N) + log log N + 1 + wS)`, and the total is multiplied by `(1+log₂N)^{w+1}`. All the errors `log log N, wS, (w+1)log(1+log₂N)` are `O((log N)^{1/2-η} log log N) = o(L(N))`. Choose η with `√(1/2-3η) ≥ 1/√2 - ε/2`.
 The terms with m = 0 are ≤ (1+log₂N)^w ‖Q‖, much smaller than the claim since `√N` dominates.
 The conclusion is for `dirichletSidon N`: the bound is a member of the set of the definition (`csInf_le`).
 Implementation: put `ℓ = log N`, `u = log ℓ`, and treat the asymptotic statements separately (`isLittleO` lemmas `isLittleO_log_rpow_atTop`), composed with `tendsto_natCast_atTop_atTop` and `Real.tendsto_log_atTop`.
**Additions of the referee rv3.** η < 1/6 is needed (so that 1/2 - 3η > 0). The sum over primes is bounded at N, not at N/k (monotone in N; N/k can be 1). For n = kl only existence is needed (`exists_eq_mul_smooth_rough`). The second projection condition can be `Ω(n) = Ω(k) + m`. For m = 1 use `bohnenblustHille` with m = 1 (constant 1, exponents 1); or, without polynomials: the l are primes > w; take χ with `χ(l) = conj(a_{kl})/|a_{kl}|` (1 if a_{kl} = 0, and at the other primes).

## Implementation notes
* `sum_norm_rough_le`: the variables are the primes `w < p ≤ N`; the exponent of `l` is `l.factorization` restricted to them. The estimate through Theorem 1 and Hölder is a private lemma (`sum_norm_le_of_supNorm_le`). `m = 1` needs no separate argument: `bohnenblustHille` and Hölder cover it (only `(1+1/(m-1))^{m-1} ≤ e` is split). The projection uses the functions `v_p` (`p ≤ w`) and `Ω`, with value `Ω(k) + m`.
* The bound `D` of the estimate is `exp(ℓ - m log(w/2) + wS)`, with `ℓ = log N` and `S` the sum over the primes `≤ N`; it does not depend on `k`.
* The term `m = 0` is bounded by the same quantity as the others, so the total is `(1+log₂N)^{w+1}` times one bound.
* `η = ε²/12`, after reducing to `ε ≤ 1`. The only asymptotic input for the error terms is `log ℓ ≤ c ℓ^{2η}`; the errors are then `≤ (6+2C) ℓ^{1/2-η} u`.
* `2^Ω(n) ≤ n` is `ArithmeticFunction.two_pow_cardFactors_le` of Tau Ceti. The lemmas on `logScale` are in `LogScale.lean`, together with those used by Corollary 2.

Quality pass:
* `sum_norm_le_of_supNorm_le` is split into `exists_isHomogeneous_of_primeFactors` (the polynomial) and `sum_norm_le_card_rpow_mul` (Hölder); `(1+1/(m-1))^{m-1} ≤ e` is `Real.one_add_inv_pow_le_exp`.
* The projection in `sum_norm_rough_le` is `norm_sum_rough_mul_le_dirichletSup`, with the functions `blockDegree` (`v_p` and `Ω`) and `filter_blockDegree_eq_image`.
* The estimate uses `card_rough_div_le_exp` (the bound `D`) and `sum_norm_block_le` (one block `k`, `m`).
