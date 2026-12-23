# M8. Primes and smooth numbers (`SmoothNumbers.lean`)
Tau Ceti `NumberTheory/Chebyshev/Mertens/Basic.lean` has Mertens' theorems on `Nat.primesLE`: `abs_sum_primesLE_filter_gt_log_div_sub_log_div_le` (interval form: `|Σ_{y<p≤x} log p/p - log(x/y)| ≤ 2(log 4+4)`), `exists_abs_sum_primesLE_one_div_sub_log_log_sub_le` (second theorem).
1. `exists_sum_primes_one_div_le`: from the second theorem, `Σ_{p≤N}1/p ≤ log log N + |B| + 2(log4+4)/log 3`.
2. `eventually_le_sum_primes_one_div`: for z = y^{1-δ} < p ≤ y, `1/p ≥ (log p/p)/log y`; so the sum is ≥ `(δ log y - 2(log 4+4))/log y ≥ δ/2` for y large.
3. `le_card_smoothWindow`: induction on j. **j = 0**: x ≤ y, every n ∈ (x/4, x] is y-smooth; their number is ⌊x⌋-⌊x/4⌋ ≥ x/4: if x < 2 it is 1; if x ≥ 2 it is ≥ 3x/4-1 ≥ x/4.
   **j → j+1**: if x ≤ y z^j use the case j and ρ^{j+1} ≤ ρ^j. If x > y z^j ≥ y (y > 0 since 1 ≤ x ≤ y z^{j+1}): for each prime p ∈ (z, y], `1 ≤ x/p` (p ≤ y < x), `x/p ≤ y z^j` (p > z, x ≤ y z^{j+1}), `x/p ≤ X`; the map `n' ↦ pn'` sends `smoothWindow (x/p) y` into `smoothWindow x y`. So `Σ_p #W(x/p) ≤ Σ_{n∈W(x)} #{p ∈ (z,y] : p | n}` (double counting,
   `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` or `card_sigma`), and a number n ≤ X has at most `log X/log z ≤ K` prime factors > z (their product divides n: `z^{#} ≤ n`). Hence `K #W(x) ≥ Σ_p (x/(4p))ρ^j ≥ (x/4)ρ^jρK`. Divide by K > 0.
4. `card_rough_le` (Rankin): t = w/2. For l ≤ N with Ω(l) = m and prime factors in (w, N]: `1 ≤ (N/l) t^{Ω(l)} t^{-m}`. So the number is ≤ `N t^{-m} Σ_l ∏_{p^k||l}(t/p)^k ≤ N t^{-m} ∏_{w<p≤N}(1-t/p)^{-1}`, the sum over finitely many l being part of the product of the geometric series (t/p < 1/2). Use Mathlib's Euler products
   (`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric`, `Mathlib/NumberTheory/EulerProduct/Basic.lean`) for the completely multiplicative function `f(p) = t/p` if p > w, 0 if p ≤ w, or a finite product of finite sums (`Finset.prod_univ_sum`). `(1-u)^{-1} ≤ e^{2u}` for 0 ≤ u ≤ 1/2; `Σ2t/p ≤ wΣ_{p≤N}1/p`.
5. `card_smooth_le`: k ↦ (v_p(k))_{p ≤ w} is injective, with values ≤ log₂N (`Nat.ordProj_le`, `Nat.le_log_of_pow_le`; injectivity `Nat.eq_of_factorization_eq`); the number of primes ≤ w is ≤ w. Map to `Fin w → Fin (1+log₂N)`, p ↦ index p-1.

## Implementation notes
* The proof follows the plan. No hypothesis `z < y` is needed in `le_card_smoothWindow`; `card_rough_le` holds for all `w > 0`.
* Item 3: in the step, `p` divides `p n'` and the double counting is `sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`; the bound on the number of prime factors `> z` is a private lemma.
* Item 4: Rankin's weight is built as a monoid homomorphism `ℕ →* ℝ` (private `rankinWeight`), and Mathlib's Euler product over `primesBelow (N + 1)` is used; `(1-u)⁻¹ ≤ 1 + 2u ≤ e^{2u}`.
* Item 5: the exponent vector is indexed by `Fin w`, `i ↦ v_{i+1}(k)`.
* The injection `n ↦ pn` of item 3 is the private lemma `card_smoothWindow_div_le`; the Euler product bound of item 4 is `sum_rankinWeight_le`.
