# Review rv2: modules M5–M8 (Bohr radius, random polynomials, Bohr's correspondence, smooth numbers)

Read: the PDF in full (the displays of pp. 488, 493, 494 as images), the `.lean` files and the documents M5–M8, `Defs.lean`, the statements of M0 and M4, and the places where M9 and M10 use these modules.
Checks: by hand, in Python, and in Lean (`scratch/rv2_*.lean`, gitignored; list at the end).

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M5 `BohrRadius` | all true and faithful; accept as they are | right; two passages must be rewritten (5.1, 5.2); a shorter proof is given in 5.2 |
| M6 `RandomSigns`, `RandomPolynomials` | all true and faithful, constants verified; accept | right; library names added (6.2–6.4) |
| M7 `BohrCorrespondence` | all true; accept | right; two gaps (7.1, 7.2) and an import (7.3) |
| M8 `SmoothNumbers` | all true; **one unused hypothesis to remove before the freeze** (8.1) | right; one library name does not exist (8.4) |
| NOTEBOOK 1.1, 1.2 | confirmed | wording of 1.2 (N.1) |

No blocker. One major finding (8.1). No false statement was found.

## M8
**8.1 `le_card_smoothWindow` — major: the hypothesis `hzy : z < y` is not used.** The base case does not need it. In the step, `y z^j ≥ y` uses `1 < z` and `0 < y`, and `0 < y` follows from `1 ≤ x ≤ y z^(j+1)`. If `z ≥ y` the sum is empty, so `ρ = 0`, and the statement holds.
The linter `unusedVariables` reports such a hypothesis, and GUIDE_impl tells the implementer to stop on it. The theorem without it is proved in `scratch/rv2_smooth.lean` (`le_card_smoothWindow'`, no `sorry`), by the induction of the blueprint. Fix: delete `(hzy : z < y)`:
```lean
theorem le_card_smoothWindow {y z X K ρ : ℝ} (hz : 1 < z) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hK : 0 < K) (hKX : Real.log X ≤ K * Real.log z)
    (hS : ρ * K ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊ with (z < ((p : ℕ) : ℝ)), 1 / (p : ℝ))
    (j : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hxX : x ≤ X) (hx : x ≤ y * z ^ j) :
    x / 4 * ρ ^ j ≤ (smoothWindow x y).card
```
and in the docstring "Let `1 < z`" for "Let `1 < z < y`". M10 is the only user and is not affected. The statement is not in `BohnenblustHilleChallenge.lean`.

**8.2 `card_rough_le` — minor.** `2 ≤ w` can be `0 < w`: with `t = w/2` and `p > w` one has `t/p < 1/2` for every `w > 0`. Proved in this form in `scratch/rv2_primes.lean` (`card_rough_le'`). Fix: `(hw : 0 < w)`, docstring "larger than `w > 0`".

**8.3 `exists_sum_primes_one_div_le` — minor, docstring.** It says `≤ C log log x`; the statement is `≤ C (1 + log log N)`. The statement is the convenient one. Fix the docstring: "`∑_{p ≤ N} 1/p ≤ C (1 + log log N)` for `N ≥ 3`".

**8.4 Blueprint, item 5 — minor.** `Nat.pow_factorization_le` does not exist, and `Nat.factorization_lt` (`v_p(n) < n`) is too weak. Use `Nat.ordProj_le` (`p ^ v_p(k) ≤ k`), `2 ^ v ≤ p ^ v`, and `Nat.le_log_of_pow_le`.
The map is `k ↦ fun i : Fin w ↦ k.factorization (i + 1)` into `Fintype.piFinset fun _ ↦ range (1 + Nat.log 2 N)`; injectivity is `Nat.eq_of_factorization_eq`.

**8.5 Blueprint, item 4 — minor.** The completely multiplicative function has to be constructed: `f n = if ∀ p ∈ n.primeFactors, w < p then t ^ Ω n / n else 0`, as `ℕ →* ℝ` (at `n = 0` it is `1/0 = 0`). Multiplicativity: `Nat.primeFactors_mul`, `ArithmeticFunction.cardFactors_mul`.
Then `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric` with `N + 1` (`Nat.primesLE N = primesBelow (N+1)` by definition), `sum_le_hasSum`, and `(1-u)⁻¹ ≤ 1 + 2u ≤ e^{2u}` for `0 ≤ u ≤ 1/2`.

Items 1, 2 and 3 of the blueprint are right as written, and are proved in scratch.

## M6
**6.1 `exists_signs_sum_le` — minor.** `hs : 2 ≤ s.card` is not needed: `s = ∅` is trivial, and for one vector `log 1 = 0` and the signs `ε_a = -sign v(a)` give a sum `≤ 0`. Proved without `hs` in `scratch/rv2_signs.lean`. The hypothesis is used in the written proof, so it can stay; both users have it. Recommendation: remove it, because the proof exists.

**6.2 `exists_signs_supNorm_le`: verified.** `2eπ/35 = 0.48798… < 1/2`; with `e < 2.7182818286` and `π < 3.15` the product is `0.4893 < 1/2`, so the margin is enough. Mathlib's Schwarz lemma `Complex.dist_le_div_mul_dist_of_mapsTo_ball` has the *closed* ball as target, so `‖h(s) - h(0)‖ ≤ 2eN` is enough and no strict inequality is needed. The case `N = 0` needs no separate treatment.
The complete deduction from the statements of M0 and `RandomSigns` is in `scratch/rv2_signs_poly.lean`. Index type for the signs: `A = ↥P.support`.

**6.3 `bohrRadius_pow_le`, blueprint — minor.** Name the library lemma for the coefficients of `(∑ X_i)^m`: `MvPolynomial.coeff_sum_X_pow_of_fintype` (`= d.multinomial` if `|d| = m`). `Nat.multinomial` is by definition a quotient `(∑)! / ∏ (d i)!`, so `m!/α! ≤ m!` is `Nat.div_le_self`. Complete deduction in `scratch/rv2_random.lean`.

**6.4 `bohrRadius_le_two_mul_sqrt`: verified for all `n > 1`.**
 - `log n ≥ n/36` holds for `2 ≤ n ≤ 188`. The three ranges of the blueprint are right. Two ranges after 24 suffice: `25 ≤ n ≤ 108` with `log n ≥ 3`, and `109 ≤ n ≤ 148` with `log n ≥ 4.5` (`e⁹ ≤ 2.7182818286⁹ < 109²`).
 - `n ≥ 149`: `35m ≤ e^m` for `m ≥ 6`, the case `m = 6` (`1.394·10⁷ ≤ 6.4·10⁷`), and the step `e(m+1)² ≤ 8m²` are right (checked for `m < 400`, and proved for all `m ≥ 6`).
 - The complete proof from `bohrRadius_pow_le`, `bohrRadius_le_one_third` and `isGreatest_bohrRadius` is in `scratch/rv2_random.lean`.
 - Numerically the best bound obtained from `bohrRadius_pow_le` and `1/3` is at most `1.518 √(log n/n)` (maximum at `n = 95`; tested for `n < 3000` and `n = 10^k`, `k < 40`).

**6.5 `exists_choose_rpow_le_pow_mul_sidonConst`, blueprint — minor.** The proof needs that the number of monomials is *equal* to `D`; `card_support_le_choose` of M0 gives only `≤`. Full text:
 > Let `A = Finset.finsuppAntidiag univ m` in `Fin n →₀ ℕ`; `#A = D` by `Finset.card_finsuppAntidiag_nat_eq_choose`. Let `P = Σ_{α∈A} monomial α 1`; its support is `A` and it is `m`-homogeneous. Let `Q` be the polynomial of `exists_signs_supNorm_le`. Then `coeffSum Q = D` and `‖Q‖ ≤ 2√(2n log(35m) D)`,
 > so `D ≤ S(m,n)·2√(2n log(35m))·√D`, and `√D ≤ 2√(2n log(35m)) S(m,n)` (`D > 0`). By `Nat.pow_le_choose m (n+m-1)`, `n^m/m! ≤ D`, and by `Nat.factorial_le_pow`, `m! ≤ m^m`; so `(n/m)^m ≤ D` and `√(n/m) ≤ D^{1/(2m)}`.
 > Hence `D^{(m-1)/(2m)} √(n/m) ≤ D^{(m-1)/(2m)} D^{1/(2m)} = √D`, and `D^{(m-1)/(2m)} ≤ 2√(2m log(35m)) S(m,n) ≤ 2√70·m·S(m,n) ≤ 17·2^m S(m,n) ≤ 34^m S(m,n)`.

**6.6 The same theorem, faithfulness — minor, optional.** The paper compares `S(m,n)` with the whole right side of (6). The statement compares it with the binomial factor only. They are equivalent up to the value of `c`, since `(1+1/(m-1))^{m-1} √m (√2)^{m-1} ≤ e·2^m·(√2)^m`. One sentence in the docstring is enough.

**6.7 Hypotheses `hn : 1 ≤ n`** of `exists_signs_supNorm_le` and `bohrRadius_pow_le`: the statements also hold for `n = 0`, but the written proofs use `hn`. No change.

## M5
All the statements were tested at `n = 0`, `n = 1` and `m = 0`. `K_0 = 0`, because the set is unbounded, and this is why `1 ≤ n` appears. In `sum_norm_coeff_mul_pow_le`, `bohrRadius_le_one_third`, `one_third_mul_sqrt_le_bohrRadius`, `theorem2` and `bohrRadius_le_min_one_div_iSup` it could be omitted by junk values. I recommend to keep it.
`le_bohrRadius_of_tsum_le` needs `hs`, since `∑' = 0` for a divergent series. The `⨆` of [16, Th. 2.2] is over a bounded family (`C_m^{1/m} ≤ √n`), so there is no junk value. The upper estimate in the PDF is `min(1/3, 1/sup)`, as in Lean. All the casts are to `ℝ` (checked with `pp.coercions.types`).

**5.1 Theorem 2, blueprint, case `m ≤ n` — minor (unreadable passage, "`≤ n m^{m-1}·…`", "`m^{m-1}·m^0…`").** Replace by:
 > *`m = 1`*: `S(1,n) = 1` and `r = ε√(log n/n) ≤ ε ≤ e·2√e·ε`.
 > *`2 ≤ m ≤ n`*: `D ≤ (2en/m)^m`, so `D^{(m-1)/(2m)} ≤ (2en/m)^{(m-1)/2}` and
 > `r^m S(m,n) ≤ ε^m (log n/n)^{m/2} e√m 2^{(m-1)/2}(2en/m)^{(m-1)/2} = e√m·ε^m 2^{m-1} e^{(m-1)/2}·((log n)^m/(n m^{m-1}))^{1/2}`.
 > Now `(log n)^m ≤ n·m!` (`Real.pow_div_factorial_le_exp` with `x = log n`) and `m! ≤ m^{m-1}` (Tau Ceti `Nat.factorial_le_pow_sub_one`), so the last factor is `≤ 1` and `r^m S(m,n) ≤ e√m (2√e ε)^m`.
 > *`m > n`*: `D ≤ (2e)^m`, `D^{(m-1)/(2m)} ≤ (2e)^{(m-1)/2}` and `(log n/n)^{m/2} ≤ 1`: `r^m S(m,n) ≤ e√m·ε^m 2^{m-1}e^{(m-1)/2} ≤ e√m(2√e ε)^m`.
 > *Choice of ε*: `√m ≤ 2^m`; with `q = 4√e ε = 1/(1+2e)` the sum is `≤ e Σ_{m≥1} q^m = eq/(1-q) = 1/2`. So `ε = 1/(4√e(1+2e)) = 0.0235…` works.

 The claim was also checked numerically for `n < 300`, `n = 10^k` with `k < 15`, and `m < 300`.

**5.2 `eventually_mul_sqrt_le_bohrRadius`, blueprint — minor (cases not written), and a simplification.** The regimes and the exponents of the blueprint are right (its three bounds, before the use of `n_0`, were also checked numerically for five values of `c` and `n` up to `10⁶`). Missing: `c ≤ 0`; the term `m = 1` in the uniform bound (Corollary 1 needs `m ≥ 2`); an explicit condition on `n_0`.
The following proof has no powers `D^{(m-1)/(2m)}` or `(m!)^{1/(2m)}` after the first step, and no `q`. It is formalized completely in `scratch/rv2_asymp.lean` (from `corollary1`, `sidonConst_one`, `sidonConst_le_sqrt_choose`, `sidonConst_nonneg`, `isGreatest_bohrRadius`, `le_bohrRadius_of_tsum_le`). I propose it as the text of the blueprint:
 > **Step 1.** For `m, n ≥ 1`: `S(m,n) ≤ e m (√2)^m √(D/n)`. For `m, n ≥ 2`: `(n/m)^m ≤ n^m/m! ≤ D` (`Nat.pow_le_choose`, `Nat.factorial_le_pow`), so `√(n/m) ≤ D^{1/(2m)}` and `D^{(m-1)/(2m)} = √D/D^{1/(2m)} ≤ √m √(D/n)`; insert this in Corollary 1, with `(1+1/(m-1))^{m-1} ≤ e`. For `m = 1`, `D = n` and `S(1,n) = 1`. For `n = 1`, `D = 1` and (8) gives `S ≤ 1`.
 > So with `r = c√(log n/n)`: `r^m S(m,n) ≤ e m (√2)^m (r^{2m} D/n)^{1/2}`, and only `r^{2m} D/n` has to be estimated. Always `D ≤ (n+m)^m/m!` (`Nat.choose_le_pow_div`).
 > **Step 2, uniform bound.** Let `n ≥ 2` and `2e log n ≤ √n`. Then `(log n/n)^m D/n ≤ 4`, so `r^m S(m,n) ≤ 2e m (√2c)^m` for all `m ≥ 1`.
 > *`m² ≤ n`*: `(n+m)^m ≤ n^m e^{m²/n} ≤ e n^m` and `(log n)^m/m! ≤ n` (`Real.pow_div_factorial_le_exp`): the quantity is `≤ e`.
 > *`m² > n`*: `n + m ≤ 2√n·m` and `m^m/m! ≤ e^m`, so `D ≤ (2e√n)^m` and the quantity is `≤ (2e log n·√n/n)^m ≤ 1`.
 > **Step 3.** For fixed `m`, `D ≤ n^m` (`Nat.multichoose_eq`, Tau Ceti `Nat.multichoose_le_pow`), so `r^{2m}D/n ≤ c^{2m}(log n)^m/n → 0` (`Real.isLittleO_pow_log_id_atTop`).
 > **Step 4.** If `c ≤ 0`, the left side is `≤ 0 < K_n` for `n ≥ 1`. If `0 < c < 1/√2`, then `√2c < 1`, `Σ 2e m(√2c)^m < ∞` (`summable_pow_mul_geometric_of_norm_lt_one`), and by `tendsto_tsum_of_dominated_convergence` `Σ_{m≥1} r^m S(m,n) → 0`; so it is `≤ 1/2` for `n` large, and the criterion applies.

 The same Step 1 also gives Theorem 2, with `m` in place of the `√m` of the paper, which is enough: `(log n/n)^m D/n ≤ (2e)^m` for all `m ≥ 1`, `n ≥ 2` (`m ≤ n`: `D ≤ (2n)^m/m!`; `m > n`: `D ≤ (2e)^m`), so `r^m S(m,n) ≤ e m (2√e ε)^m`. This is `theorem2'` in the same file, with `γ = 1/(32√e)`. It is shorter than the paper's argument (which is the text in 5.1): decide before the freeze which one the blueprint prescribes, because GUIDE_impl asks the implementer to follow the written proof and to tag shorter ones SIMPLIFICATION.

**5.3 `isGreatest_bohrRadius` — minor, simplification.** No continuity in `r` is needed for closedness: if `‖z_i‖ < sSup S` for all `i`, take the largest `‖z_i‖` (`Finite.exists_max`, `n ≥ 1`) and `r ∈ S` above it (`exists_lt_of_lt_csSup`). Continuity is used only in the equivalence with `Σ|a_α| r^{|α|} ≤ ‖P‖`.
Order of the file: nonemptiness of `S` comes from the criterion with `r = 1/(3√n)`. So first prove the criterion in the form `r ∈ S`, then (9) left, then `isGreatest_bohrRadius`, then the frozen statements. Done in this order in `scratch/rv2_bohr.lean`, with both inequalities of [16, Th. 2.2] except `K_n ≤ 1/3`.

**5.4 Lemma 3 and `K_n ≤ 1/3`:** the written proofs are right (`1 + (1+a)a^M`, `r ≤ 1/(1+2a)`). `TauCeti.norm_deriv_div_one_sub_norm_sq_le` exists with the open ball, as the document says. Not formalized by me.

## M7
**7.1 Nonresonance of `log p` — minor (gap).** Neither Mathlib nor Tau Ceti has the linear independence of the `log p`. A proof with the hypothesis of `TauCeti.AddCircle.denseRange_coe_add_mul_iff` is in `scratch/rv2_primes.lean` (`nonresonant_log`):
 > From `Σ k_p log p = 0`, `Σ (k_p)⁺ log p = Σ (k_p)⁻ log p`; so `∏ p^{(k_p)⁺} = ∏ p^{(k_p)⁻}` in `ℕ` (`Real.log_prod`, `Real.log_injOn_pos`). Take `v_q` (`Nat.factorization_prod_apply`, `Nat.Prime.factorization_pow`): `(k_q)⁺ = (k_q)⁻`, so `k_q = 0`.

**7.2 `χ_s(n) = n^{-s}` — minor (gap).** For `s = 0` the function `n ↦ (n:ℂ)^(-s)` is not a `ℕ →*₀ ℂ`, because `0^0 = 1` in Lean. Define `χ_s 0 = 0` and `χ_s n = n^{-s}` for `n ≠ 0`; the sums run over `Icc 1 N`, so nothing else changes. Needed for `t = 0` and in `norm_dirichletPoly_le_of_re_nonneg`.

**7.3 Import — minor.** The proof uses `Polydisc.lean`, but `BohrCorrespondence.lean` imports only `Defs`. There is no cycle. Add `public import BohnenblustHille.Polydisc` now, and "M0" in the row of M7 in `blueprint/README.md`.

**7.4** The averaging step for a general finite set `A` and a bound valid for all `χ`, the induction on `S`, the coefficients, and the main theorem are proved in `scratch/rv2_bohrcorr.lean` from the statements of `Polydisc.lean`. The statements are right also for `N = 0` (`S(0) = 0`) and for values of `χ` at primes `> N`.

## NOTEBOOK
**N.1 Item 1.2 is right; I tried to refute it and could not.** With `r = c√(log n/n)` and `m = ⌊log n⌋ + 1`, the single term given by (8) is `r^m √D ≈ (c√e)^m (2πm)^{-1/4}`, so for `c > 1/√e` it tends to infinity and the sum cannot be `≤ 1/2`.

| `log n`, `c = 0.70` | term from (8) at `m = ⌊log n⌋+1` | sum, threshold `log n` | sum, threshold `2 log n` | sum, Corollary 1 only |
|---|---|---|---|---|
| 50 | 213 | 754 | 211.0 | 211.0 |
| 100 | 2.3·10⁵ | 7.4·10⁵ | 300.8 | 300.8 |
| 200 | 3.3·10¹¹ | 1.1·10¹² | 261.3 | 261.3 |
| 400 | 7.8·10²³ | 2.6·10²⁴ | 83.8 | 83.8 |
| 700 | 3.2·10⁴² | 1.1·10⁴³ | 8.4 | 8.4 |

(The last two columns tend to 0; the convergence is slow because `√2·0.70 = 0.99`.)
In exponents, with `m = κ log n`: Corollary 1 gives `(κ/2)(log(2c²/κ) + 1) - 1/2`, whose maximum, at `κ = 2c²`, is `c² - 1/2`: negative exactly for `c < 1/√2`. Inequality (8) gives `(κ/2)(log(c²/κ) + 1)`, negative exactly for `κ > c²e`. So the threshold must be `κ ≥ e/2 = 1.359…`, and the point where (6) and (8) are equal is `κ = 1/log 2 = 1.4427`, as the notebook says.
Suggested wording (minor): say that what fails is the *method* as printed, not the estimate `b(n) ≥ 1/√2 + o(1)`; and that the natural threshold is `log n/log 2`, where (6) and (8) are equal.

**N.2 Item 1.1 is right:** `Σ_{m>1}` appears three times on p. 493 (once in the first display, twice in the last one).

## Practical remark for the implementers
In this version of Mathlib several names have changed, and the deprecation warnings are not allowed: `Finset.prod_le_prod₀`, `Finset.prod_le_one₀` for ordered fields (the names without `₀`, used in `M0_Polydisc.md`, are now for ordered monoids), `ite_eq_left/right` for `if_pos/if_neg`, `dite_eq_left` for `dif_pos`, `Real.exp_natCast_mul` for `Real.exp_nat_mul`, `Set.mem_ofPred_eq` for `Set.mem_setOf_eq`, `continuous_subtypeVal`.

Tau Ceti imports needed: M5 `TauCeti.Data.Nat.Choose.Bounds`, `TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative` (and `TauCeti.Data.Nat.Factorial.Basic` for the text of 5.1); M7 `TauCeti.Analysis.Fourier.Kronecker`; M8 `TauCeti.NumberTheory.Chebyshev.Mertens.Basic`. All were imported in scratch and are compiled.

Not formalized by me, checked by hand only: `wiener`, `bohrRadius_le_one_third` (and `bohrRadius_one`), `exists_tendsto_zero_le_bohrRadius_div`, `formula10`, `exists_choose_rpow_le_pow_mul_sidonConst`, `norm_dirichletPoly_le_of_re_nonneg`, `isLeast_dirichletSidon` and the elementary lemmas on `dirichletSup`.

## Scratch files (worktree rv2, `scratch/`)
Free of `sorry`:
- `rv2_smooth.lean`: `le_card_smoothWindow'` (without `hzy`), `card_smooth_le'`.
- `rv2_primes.lean`: `exists_sum_primes_one_div_le'`, `eventually_le_sum_primes_one_div'`, `card_rough_le'` (`0 < w`), `nonresonant_log`.
- `rv2_signs.lean`: `exists_signs_sum_le'` (without `hs`), `exists_norm_sub_exp_le'`.

Complete, but using statements of the scaffold that are still `sorry` as black boxes:
- `rv2_signs_poly.lean`: `exists_signs_supNorm_le'` (from M0 and `RandomSigns`).
- `rv2_random.lean`: `bohrRadius_pow_le'`, `bohrRadius_le_two_mul_sqrt'` (from M5 and the other statements of M6; its lemmas `six_le` and `log35` are free of `sorry`).
- `rv2_asymp.lean`: `sidon_le_sqrt`, `uniform_bound`, `eventually_mul_sqrt_le_bohrRadius'`, `uniform_bound_two`, `theorem2'` (from M4 and the first statements of M5).
- `rv2_bohr.lean`: `mem_S_iff` (free of `sorry`), `mem_S_of_tsum_le`, `third_mem_S`, `isGreatest_bohrRadius'`, `one_div_three_mul_iSup_le_bohrRadius'`, `bohrRadius_le_one_div_iSup'` (from M0, `wiener`, M4).
- `rv2_bohrcorr.lean`: `exists_hom`, `proj_step` (free of `sorry`), `norm_sum_mul_le_dirichletSup'`, `forall_proj`, `norm_coeff_le'` (from M0 and `norm_dirichletPoly_le_dirichletSup`).
