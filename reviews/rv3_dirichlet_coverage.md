# Referee rv3: Dirichlet part (M9–M12), coverage, notebook

Read: the PDF in full (13 pages), all the `.lean` files, blueprint M3–M12, `NOTEBOOK.md`, the comparator files. `scripts/lbuild BohnenblustHille.Corollary2` builds.
Method: proofs checked by hand; numerics in Python; the pieces marked [Lean] are proved without `sorry` in `scratch/rv3_*.lean` (list at the end).

## Verdicts
| Part | Verdict |
|---|---|
| M9 `SidonUpper` | statements true and faithful; proof correct; minor additions |
| M10 `SidonLower` | statements true and faithful; proof correct; one library name is a trap |
| M11 `PartialSums` | statements true and faithful; proof correct; superfluous hypotheses in one lemma; two library names do not exist |
| M12 `Corollary2` | statements true and faithful; second half correct; first half has a small gap; its first NOTEBOOK remark is false |
| Coverage | all numbered theorems, corollaries and lemmas are there; the missing formulas are background that the paper quotes and does not use |
| NOTEBOOK §1 | item 4 is **wrong**; item 5 overstates; item 2 is right (I could not refute it); the others are right |

No blocker: no false Lean statement was found. Three majors: findings 1, 2, 3.

## Findings
**1. (major, process) `theorem1`, `corollary1`: `hn : 1 < n` is unused.** `theorem1` is `bohnenblustHille hm hP`, and the linter then reports "Variable name `hn` is not explicitly referenced" (tested, `rv3_interfaces.lean`). GUIDE_impl forbids silent hypotheses (`_h`, `have _ := h`) and asks to stop at them, so the implementer is blocked.
`corollary1` is the same: Hölder and `card_support_le_choose` do not use `n`; for `n = 0` both sides are 0, for `n = 1` the binomial is 1. [Lean: proved without `hn` in `rv3_cor1.lean`.]
*Fix*: delete `(hn : 1 < n)` in both, and write in the docstrings "the paper supposes also `n > 1`, which is not needed" (NOTEBOOK item 10 says it already). Generate the challenge file again.

**2. (major, notebook) NOTEBOOK item 4 is false: the display on p. 494 is right as printed.** The inner sum of the paper is `Σ_{n=1}^{n_{k+1}}`, not a sum over the block `(n_k, n_{k+1}]`. So `|a_n|` is counted for *every* k with `n_{k+1} ≥ n`, and its coefficient on the right is the tail `Σ_{k: 2^{k+1} ≥ n} w(2^k)`, `w(t) = t^{-1/2}e^{cL(t)}`.
Let c ≥ 0 and `2^k < n ≤ 2^{k+1}`. L is nondecreasing on [1,∞) (value 0 on [1,e]), so with `E = e^{cL(2^{k+1})}`:
`w(n) ≤ 2^{-k/2}E ≤ (2^{-1/2} + 2^{-1})2^{-k/2}E ≤ w(2^{k+1}) + w(2^{k+2})`.
The case n = 1 is in the term k = 0 (`w(1) = 1`), and for c < 0 w is decreasing, so the term n_k is enough. [Lean: `weight_le` in `rv3_item4.lean`.] Numerically, for n ≤ 2·10⁵ and c = 0, 0.2, 0.5, 0.6, 0.7, 1/√2 the quotient w(n)/(tail) is at most 0.293.
Only the comparison with the *single* term k fails, and only for small n: for c = 1/√2, `w(4) = 1.138 w(2)`, and w decreases for t > 7.81.
*Fix*: keep the number 4 (the numbers are used in `fixed/` and in section 4) and replace the text by: "**First display (p. 494).** It is right as printed. The factor `exp(cL(n))` increases, so the term n is not always below the term k of its own block (c = 1/√2, n = 4), but n is counted in all the later inner sums, and two of them are enough." If the display on p. 494 was changed in `fixed/` because of this item, undo that change (an explanatory sentence can stay). Correct the first NOTEBOOK remark of `blueprint/M12` ("the display holds only for large k, or up to a constant" is false).

**3. (major, notebook) NOTEBOOK item 5 overstates.** What is right: Q_j with j > k interferes in the window k; from one j to the next the coefficients decrease by about 1/2; the constant C independent of k does not follow from the reason that is given; the repair with disjoint windows is correct. What must change:
 - "the coefficients of the polynomials of [12] are of size about …" is stated as a fact, but section 2 says that [12] was not at hand. Write "in the construction with random signs on smooth numbers (we have not seen [12])".
 - "the sum of the later ones is as large as the main term": in that construction it is slightly *smaller*. With the saddle-point approximation of Ψ(4^k, y), y = exp(L/√2), the quotient (later terms)/(main term) is 0.917, 0.933, 0.955, 0.968 for k = 10, 20, 40, 60 without the factor `e^{-εL}`, and 0.852, 0.880, 0.914, 0.932 with ε = 0.1. It seems to tend to 1.
   So the triangle inequality gives a bound with a factor `1 - q_k → 0` in place of C. If `1 - q_k` is not smaller than exp(-o(L)) (with the coefficient quotient ≤ 1/2, the factor `e^{-ε(L(4^{k+1})-L(4^k))}` gives `1 - q_k ≳ ε√(log k/k)`), the conclusion of the paper survives.
 - *Fix*, proposed text: "…so they decrease only by a factor of about 1/2, and the sum of the later ones is comparable with the main term (the quotient seems to tend to 1). Hence a constant C independent of k does not follow from this remark; one would have to follow the loss, or use the randomness of the signs. It is simpler to keep only the integers of `[n_{2(k-1)}, n_{2k})` …". Call it a gap in the exposition, not an error.

**4. (minor) `integrable_trapezoidKernel`: `ha`, `hab` are not needed**, and a natural proof does not use them (same linter problem as 1). *Fix*: `theorem integrable_trapezoidKernel (a b : ℝ) : Integrable (trapezoidKernel a b)`. [Lean: full proof in `rv3_kernel.lean`.] For a = b the kernel is 0 in Lean.

**5. (minor, M8) `le_card_smoothWindow`: `hzy : z < y` is probably unused.** The written proof never cites it, and the statement is true without it: if y ≤ z the sum is empty, so ρK ≤ 0, ρ = 0, and only j = 0, x ≤ y remains. *Fix*: delete `hzy` before the freeze. The proof uses `y > 0` (in `y z^j ≥ y`); without `hzy` it follows from `1 ≤ x ≤ y z^j` and `z > 0`.

**6. (minor) docstring of `logScale`** (`Defs.lean`): "For `x < e` … the value is `0`" is false for 1/e < x < 1, where both logarithms are negative: `logScale (1/2) > 0` [Lean]. *Fix*: "For `1 ≤ x ≤ e` (in particular `x = 1, 2`) the product is not positive and the value is `0`." No statement is affected: only x = n and x = 4^k occur, and at n = 0 the value is 0 by `log 0 = 0`.

**7. (minor) `summable_of_lt`, proof: gap.** One needs `Σ (k+1) exp(-(c'-c) L(2^{k+1})) < ∞`. `summable_exp_neg_mul_logScale` has base 4 and no factor k+1, so it is not enough. *Fix*: add the private lemma (b > 1, ε > 0, j ∈ ℕ)
`Summable fun k : ℕ ↦ (k : ℝ) ^ j * Real.exp (-ε * logScale (b ^ k))`. Proof: L(x) ≥ √(log x) for x ≥ e^e, so the term is ≤ k^j exp(-ε√(log b)√k) = O(k^{-2}). [Lean: `summable_pow_mul_exp_neg_mul_logScale`; it contains `summable_exp_neg_mul_logScale` with b = 4, j = 0.] For Corollary 2: b = 2, j = 1, shifted by one.
Also: n = 0 and n = 1 are in no block (n_k, n_{k+1}], k ≥ 0; they are two separate terms. `monotoneOn_logScale : MonotoneOn logScale (Set.Ici 1)` [Lean] is what the blocks need.

**8. (minor) `exists_not_summable_of_gt`: shorter steps for the implementer.**
 - *Instead of "L(4^k) - L(4^{k-1}) is bounded"* (true, but it needs an asymptotic computation): `L(4^{k+1}) ≤ (1 + 1/k) L(4^k)` for k ≥ 2 [Lean: `logScale_pow_succ_le`]. Then `L(4^{k-1}) ≥ (1 - 1/k)L(4^k)`, and the block sum is ≥ `exp((2ε - c/k)L(4^k)) → ∞`.
 - *f(s) is the limit of the partial sums*: the whole sequence converges, because `|a_n| ≤ 1` and Re s > 1; the subsequence N = 4^K is `Σ_{k≤K} e^{-εL(4^k)}Q_k(s) → f(s)`; the limits agree. No `HasSum.sigma`.
 - *Definition of a*: `a n = exp(-εL(4^k)) a_n^{(k)}` with `k = Nat.clog 4 n`, and 0 if k < k_0; take k_0 ≥ 1.
 - *Contradiction*: each block sum is ≤ the `tsum` (`Summable.sum_le_tsum`), and the block sums are not bounded.
 - Exponents checked: with 4ε = c - 1/√2, `c - 1/√2 - 2ε = 2ε > 0`.

**9. (minor) Library names in M8, M10 and M11.**
 - M10 `norm_prod_sub_prod_le`: the lemma of this name in Tau Ceti (`Analysis/Normed/Ring/Ultra.lean:704`) needs `IsUltrametricDist`; it is **not usable over ℂ**. Use the lemma `norm_prod_sub_prod_le_sum` of `rv3_misc.lean` [Lean]: `‖∏f - ∏g‖ ≤ Σ‖f - g‖` if all norms are ≤ 1.
 - M11 `hasSum_integral_of_summable_norm`: does not exist for the Bochner integral on ℝ. The name is `MeasureTheory.hasSum_integral_of_summable_integral_norm` (`Integral/DominatedConvergence.lean:97`).
 - M11 `differentiableOn_integral…`: nothing with this name. Use `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (`Calculus/ParametricIntegral.lean:569`); details in finding 11.
 - M8 `Nat.pow_factorization_le`: does not exist; use `Nat.ordProj_le`.
 - In this Mathlib `Finset.prod_le_one` is for ordered groups; for real factors it is `Finset.prod_le_one₀`.
 - All the other names of M7–M12 that I looked for exist, and the Tau Ceti modules `Analysis.Fourier.Kronecker` and `NumberTheory.Chebyshev.Mertens.Basic` are compiled.

**10. (minor) M9, additions to the proof.**
 - η < 1/6 is needed (not only η < 1/2), so that `1/2 - 3η > 0`.
 - The bound for the sum over primes must be used at N, not at N/k: `exists_sum_primes_one_div_le` needs N ≥ 3 and N/k can be 1. Say "S is monotone in N".
 - n = kl: only existence is needed for the upper bound (`Σ_n ≤ Σ_kΣ_mΣ_l`). [Lean: `exists_eq_mul_smooth_rough`, by `Nat.recOnMul`.]
 - The second condition of the projection can be `Ω(n) = Ω(k) + m` in place of `Σ_{p>w}v_p(n) = m`: with `v_p(n) = v_p(k)` for p ≤ w it is equivalent, and Ω is completely additive by `ArithmeticFunction.cardFactors_mul`.
 - m = 1 needs no polynomial: the l are primes > w; apply the projection inequality to χ with `χ(l) = conj(a_{kl})/|a_{kl}|` (1 if a_{kl} = 0, and at the other primes).
 - `hk` in `sum_norm_rough_le` is not necessary (if k = 0 or k > N then N/k = 0 and the sum is empty [Lean: `t_hk`]), but the proof uses `k ≠ 0`; it can stay.

**11. (minor) M11, holomorphy of `F(s) = ∫k(x)f(s+ix)dx`: complete argument.** Let `|f| ≤ M`, `Re s₀ > 0`, `ρ = Re s₀/2`. Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `ball s₀ ρ` with `F' s x = k(x) f'(s+ix)`.
For s in this ball Re(s+ix) > ρ, so the closed disc of centre s+ix and radius ρ/2 is in the half-plane, and Cauchy's estimate (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `Analysis/Complex/Liouville.lean`) gives `|f'(s+ix)| ≤ 2M/ρ`; the bound `(2M/ρ)|k(x)|` is integrable. `x ↦ f(s+ix)` and `x ↦ f'(s+ix)` are continuous (f and f' are holomorphic in the open half-plane), so the measurability is clear, and `k·f(s₀+i·)` is integrable since f is bounded.
Then `DifferentiableOn.analyticOnNhd` for both sides, equality on the open set Re s > σ₁, and `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` with `(convex_halfSpace_re_gt 0).isPreconnected`.

**12. (minor) M10, η-type details.** `K` is `ℓ/log z`; `ρ ≤ 1` needs `z ≤ N`, true for N large. The scaling `‖cQ‖ = c‖Q‖` of `dirichletSup` for c ≥ 0 is used and is in no interface: one line with `Real.mul_iSup_of_nonneg`.

**15. (minor, M8) docstring of `exists_sum_primes_one_div_le`**: it says `≤ C log log x`, the statement has `C (1 + log log N)`. The statement is right (at N = 3, log log 3 = 0.094 is small, but a constant would exist there too); *fix* the docstring.

## (A) What was checked
**M9.** `((m-1)/(2m))·m·log(w/2) = ((m-1)/2)log(w/2)` ✓. `m + 1 - ((m-1)/2)log(w/2) ≤ -(m/2)(1/2-3η)u + u + 1` when `log(w/2) ≥ (1/2-2η)u` and `2 ≤ ηu` ✓ (and `½log(w/2) ≤ u`). AM–GM: `ℓ/(2m) + (m/2)αu ≥ 2√(αℓu/4) = √α·L` ✓, and α → 1/2 gives exactly 1/√2.
Errors: `wS = O(ℓ^{1/2-η}(1+u))`, `(w+1)log(1+log₂N) = O(ℓ^{1/2-η}u)`, `u`: all o(√(ℓu)) ✓. `D ≥ 0` follows from `hD`; for m = 1 the exponent is 0 and `D^0 = 1`; for D = 0, m ≥ 2 both sides are fine ✓. `(1+1/(m-1))^{m-1} ≤ e`, `√2^{m-1} ≤ √2^m`, `√m·2^{m/2} ≤ e^m` ✓. `dirichletSidon` is an infimum over C ≥ 0, bounded below ✓.
**M10.** Constant 6: `|z| ≤ √2·√(2·#A·log(4#W)) = 2√(#A log(4#W))` ✓; `log 4/log 3 = 1.26186`; `2√(2+2·1.26186) = 4.2538`; error `≤ π log₂N/(4N) ≤ 1` for N ≥ 3 ✓; `1 ≤ √(#A y log N)` ✓. Total ≤ 5.26. [Lean: `const_six`.] y = 1: J is empty, #W = 1, 4#W = 4 ≥ 2 ✓. A = ∅ apart ✓.
Asymptotics: `j ≤ (ℓ - log y)/((1-δ)log y) + 1 ≤ ℓ/((1-δ)log y)` ✓; `log(1/ρ) ≤ ½u + C_δ` ✓; `log #A ≥ ℓ - L/(√2(1-δ)) - o(L)` ✓; `log Σ|a_n| ≥ ½ℓ - (L/√2)·½(1/(1-δ) + 1) - o(L)`, which gives exactly 1/√2 for δ → 0 ✓. (With y = e^{κL} the loss is ½(1/(2κ) + κ)L, minimal at κ = 1/√2, value 1/√2.)
`theorem3`, `eventually_le_dirichletSidon`: proved from the black boxes [Lean], so the forms with `logScale N`, the casts and the signs fit.
**M11.** Bound of `∫|k|`: `(2/π)[(a+b)/(2b) + log(b/(b-a)) + 2]` ✓ [Lean: `t_integral_abs_le`]. Transform = trapezoid, all a ≥ 0 (also a = 0, i.e. N = 1) ✓ [Lean: `integral_trapezoidKernel_mul_exp`, by inversion].
Numerically (a = log N, b = log(N+1)), `‖k‖₁` / bound: N = 1: 1.000/1.910; 2: 1.590/2.544; 10: 2.569/3.963; 100: 3.757/5.818; 1000: 4.852/7.538. The transform at 0, ±a, (a+b)/2, ±b and outside agrees with the trapezoid to 5·10⁻⁴ for three pairs (a,b).
Constant of Lemma 4: `C = (2/π)(3/log 2 + 4)` works for N ≥ 2 [Lean: `t_lemma4_const`]. Integrability: all the integrands are integrable, so no Bochner junk value enters.
**M12.** `corollary2` and `summable_norm_mul_rpow_neg_half` proved from the two halves [Lean]. n = 0: `0^{-1/2} = 0` in Lean. The class `IsHardyDirichlet` is the ℋ^∞ of the paper.

## (B) Coverage
`challenge.json` and `config.json` have the same 37 names; the definitions in the challenge file are identical with `Defs.lean`, and all 37 statements agree with those of the modules (compared by script).
| Paper | Lean | Remark |
|---|---|---|
| p. 485 Littlewood 4/3 | `littlewood_four_thirds` | ✓ |
| (1), (2) p. 486 | `bohnenblustHille_multilinear` | ✓; `C_m ≤ m^{(m+1)/2m}√2^{m-1}` is weaker |
| (3) p. 486 | `bohnenblustHille` | ✓ |
| (5) Theorem 1; (6) Corollary 1 | `theorem1`, `corollary1` | ✓ (finding 1) |
| `S(m,n)`, `S(1,n) = 1`, (7), (8), unconditional constant | `isLeast_sidonConst`, `sidonConst_one`, `exists_sidonConst_le_pow_mul`, `sidonConst_le_sqrt_choose`, `sidonConst_eq_unconditionalConst` | ✓ |
| p. 488 "right value up to c^m" | `exists_choose_rpow_le_pow_mul_sidonConst` | ✓ |
| K_1 = 1/3, (9), Theorem 2, (10), b(n) | `bohrRadius_one`, `one_third_mul_sqrt_le_bohrRadius`, `bohrRadius_le_two_mul_sqrt`, `theorem2`, `formula10`, `exists_tendsto_zero_le_bohrRadius_div` | ✓ |
| (11) Theorem 3 and its two halves | `theorem3`, `eventually_dirichletSidon_le`, `eventually_le_dirichletSidon` | ✓ |
| (12) Corollary 2; convergence on σ = 1/2 | `corollary2`, `summable_of_lt`, `exists_not_summable_of_gt`, `summable_norm_mul_rpow_neg_half` | ✓ |
| Section 2: `i ∼ j`, B, `P(z) = B(z,…,z)`, (13) | `exists_perm_comp_eq_iff`, `polarForm_comp_perm`, `polarForm_diag`, `harris` | ✓; `b_i = c_{[i]}/|i|` is the definition |
| Lemmas 1, 2, 3, 4 (15) | `blei`, `bayart`, `wiener`, `lemma4` | ✓ |
| (14) p. 492 | `sum_sqrt_sum_classCard_mul_le` | in Lean, **not in the challenge list**; I suggest adding it: it is the only numbered formula with a Lean statement that is not there |
| p. 493 [16, Th. 2.2] | `one_div_three_mul_iSup_le_bohrRadius`, `bohrRadius_le_min_one_div_iSup` | ✓ |
| (16) p. 495 | `eventually_exists_dirichletSup_le_one` | different: coefficients in (N/4, N], `‖Q‖ ≤ 1` in place of `= 1`, δ = 1; stronger for the use that is made of it |

**Not formalized** (all quoted as background, none used in a proof):
the bound of D_m on p. 486 with √2, and (4) (Queffélec); optimality of the exponents 4/3 (p. 485) and 2m/(m+1) in (1) and (3) (p. 486); Bohr's problem, T = 1/2 (p. 486); `S(m,n) ≥ c_m n^{(m-1)/2}` of [13] (p. 487); `K_n ≥ c√(log n/(n log log n))` of [15] (p. 488, weaker than Theorem 2); the estimates with 1/(2√2) of [12] and [1] (weaker than Theorem 3 and Corollary 2); Bohr's theorem on abscissas (p. 490); the results on ℓ^p balls [14].
**13. (minor)** README says "All results that the paper quotes and uses are proved": true, but add this list there. Two of them are cheap:
 - `S(m,n) ≥ c^{-m}(n/m)^{(m-1)/2}`: from `exists_choose_rpow_le_pow_mul_sidonConst` and `binom(n+m-1,m) ≥ (n/m)^m`.
 - Optimality in (3): for m ≥ 1 and 0 < q < 2m/(m+1) there is no C with `(Σ|a_α|^q)^{1/q} ≤ C‖P‖` for all n and P. From `exists_signs_supNorm_le` with coefficients 1: `D^{1/q} ≤ 2C√(2n log(35m) D)`, `D ≥ (n/m)^m`, so `m(1/q - 1/2) ≤ 1/2`, i.e. `q ≥ 2m/(m+1)`.

## (C) NOTEBOOK section 1, item by item
1. ✓ p. 493, three times. The final estimate holds for m = 1, and I checked it for m ≥ 2 (it reduces to `(log n)^m ≤ 4e n m^{m-1}`).
2. ✓ **right; I tried to refute it and could not.** For m = log n, `binom ≥ n^m/m!`, so `r^m√binom ≥ c^m(log n)^{m/2}/√(m!) = (c√e)^m` up to a power of m. Numerically (log n = 400, m = log n + 1 or larger): for c = 0.60 the logarithm of the maximum of `r^m√binom` is -6.8, for c = 0.62 it is +6.4, for c = 0.70 it is +55; for m > 2 log n and c = 0.70 it is -165. κ > e/2 = 1.359 is the right condition (`c²e/κ < 1` for c² < 1/2).
   With Corollary 1 for all m the sum does tend to 0, but slowly for c near 1/√2 (c = 0.7: the sum is still 84 at log n = 400). Crossover of (6) and (8): m/log n = 1.20, 1.30, 1.36, 1.40 for log n = 50, 100, 200, 400; limit 1/log 2 = 1.443 ✓.
3. ✓. Add: `log log n_k` with n_0 = 1, n_1 = 2 (p. 494), and the bound of [15] on p. 488, that needs n ≥ 3.
4. ✗ **false**: finding 2.
5. Partly: finding 3. The last sentence (L(n_{2k}) - L(n_{2(k-1)}) bounded) is right.
6. ✓. 7. ✓. 8. ✓ (p. 491). 9. ✓. 10. ✓.
11. ✓ all five are in the PDF.

**14. (minor) To add to the notebook.** (a) p. 490, "it adds a level precision" for "a level of precision". (b) p. 489, "Queffeléc" for "Queffélec". (c) (13), p. 491, does not say where the points z^{(j)} are; the proof of Theorem 1 uses it on the torus, i.e. on the closed polydisc (continuity), and `harris` is stated there. (d) (10), and the proof of Theorem 2 (which divides by log n), are for n > 1; for n = 1 Theorem 2 is trivial.
I found no other mathematical error: (14), the display before it (`|i|^{-1/(m+1)}|i|^{-m/(m+1)} = |i|^{-1}`), `‖P_k‖₂`, the constant `(1+1/(m-1))^{m-1}` from (13), and the bound of D_m on p. 486 from (2) and Harris were computed again and are right.

## Scratch files (in this worktree only, gitignored: copy them before it is removed; no `sorry` in them)
- `scratch/rv3_interfaces.lean`: `eventually_le_dirichletSidon`, `theorem3`, `corollary2`, `summable_norm_mul_rpow_neg_half`, `theorem1` from the results they depend on (these are still `sorry` in the modules); `t_hk`.
- `scratch/rv3_cor1.lean`: `corollary1` without `1 < n`, from `bohnenblustHille` and `Polydisc.lean` (still `sorry` there).
- `scratch/rv3_kernel.lean`: integrability of the kernel for all a, b.
- `scratch/rv3_L1.lean`: `integral_abs_trapezoidKernel_le` (integrability as a hypothesis) and the constant of Lemma 4.
- `scratch/rv3_fourier.lean`: the Fourier transform of the kernel, for every ξ; gives both `integral_trapezoidKernel_mul_exp_of_…` with `trap_eq_one`, `trap_eq_zero`.
- `scratch/rv3_logScale.lean`: `logScale_half_pos`, `logScale_eq_zero`, `monotoneOn_logScale`, `sqrt_log_le_logScale`, `summable_pow_mul_exp_neg_mul_logScale`, `logScale_pow_succ_le`.
- `scratch/rv3_misc.lean`: `norm_prod_sub_prod_le_sum`, `exists_eq_mul_smooth_rough`, `const_six`.
- `scratch/rv3_item4.lean`: `weight_le` (finding 2).
