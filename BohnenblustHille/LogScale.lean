/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# The function `√(log x log log x)`

The scale of Theorem 3 and Corollary 2 of the paper (`logScale`, defined in `Defs`): positivity,
monotonicity, comparison with `√(log x)`, behaviour along the powers of a number `b > 1`, and
summability of `k ^ j exp (-ε logScale (b ^ k))`.
-/

open Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `log 4 = 2 log 2`. -/
theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]

/-- `√x = exp (log x / 2)` for `x > 0`. -/
theorem sqrt_eq_exp_log_div_two {x : ℝ} (hx : 0 < x) : √x = Real.exp (Real.log x / 2) := by
  rw [Real.exp_half, Real.exp_log hx]

/-- `√(log x log log x)` is nonnegative (it is `0` when the product is negative). -/
theorem logScale_nonneg (x : ℝ) : 0 ≤ logScale x :=
  Real.sqrt_nonneg _

/-- `√(log x log log x)` is positive for `x > e`. -/
theorem logScale_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < logScale x := by
  have h1 : 1 < Real.log x := by
    rwa [Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx)]
  exact Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos h1))

/-- `logScale x = 0` for `1 ≤ x ≤ e`. -/
theorem logScale_eq_zero {x : ℝ} (h1 : 1 ≤ x) (hx : x ≤ Real.exp 1) : logScale x = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) ?_)
  exact Real.log_nonpos (Real.log_nonneg h1) (by rwa [Real.log_le_iff_le_exp (by linarith)])

/-- `logScale` is nondecreasing on `[1, ∞)`. -/
theorem monotoneOn_logScale : MonotoneOn logScale (Set.Ici 1) := by
  intro x hx y _ hxy
  rcases le_total x (Real.exp 1) with h | h
  · rw [logScale_eq_zero hx h]; exact Real.sqrt_nonneg _
  · have hx0 : 0 < x := (Real.exp_pos 1).trans_le h
    have h1 : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
    have h2 := Real.log_le_log hx0 hxy
    exact Real.sqrt_le_sqrt (mul_le_mul h2 (Real.log_le_log (by linarith) h2)
      (Real.log_nonneg h1) (by linarith))

/-- `logScale x ≥ √(log x)` for `x ≥ e^e`. -/
theorem sqrt_log_le_logScale {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    √(Real.log x) ≤ logScale x := by
  have hx0 := (Real.exp_pos _).trans_le hx
  have h1 : Real.exp 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have h2 : 1 ≤ Real.log (Real.log x) := by
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right ((Real.exp_pos 1).le.trans h1) h2)

/-- `logScale x` tends to infinity with `x`. -/
theorem tendsto_logScale_atTop : Tendsto logScale atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
  exact sqrt_log_le_logScale hx

/-- `logScale (b ^ k)` tends to infinity with `k`, for `b > 1`. -/
theorem tendsto_logScale_pow {b : ℝ} (hb : 1 < b) :
    Tendsto (fun k : ℕ ↦ logScale (b ^ k)) atTop atTop :=
  tendsto_logScale_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb)

/-- The numbers `k ^ j exp (-ε logScale (b ^ k))` are summable, for `b > 1` and `ε > 0`. -/
theorem summable_pow_mul_exp_neg_mul_logScale {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε)
    (j : ℕ) : Summable fun k : ℕ ↦ (k : ℝ) ^ j * Real.exp (-ε * logScale (b ^ k)) := by
  have hlb := Real.log_pos hb
  set d := ε * √(Real.log b) with hd
  have hd0 : 0 < d := by positivity
  have h1 : (fun x : ℝ ↦ x ^ (2 * j + 4 : ℕ) * Real.exp (-d * x)) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
    have := (isLittleO_exp_neg_mul_rpow_atTop hd0 (-((2 * j + 4 : ℕ) : ℝ))).isBigO
    refine ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ (2 * j + 4 : ℕ)) atTop).mul this).trans ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]
  have h2 := h1.comp_tendsto (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine summable_of_isBigO_nat (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  obtain ⟨C, hC⟩ := h2.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  have h3 : ∀ᶠ k : ℕ in atTop, Real.exp (Real.exp 1) ≤ b ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop _
  filter_upwards [hC, h3, eventually_gt_atTop 0] with k h4 h5 h6
  have h6' : (0 : ℝ) < k := Nat.cast_pos.2 h6
  have h7 := sqrt_log_le_logScale h5
  rw [Real.log_pow, Real.sqrt_mul h6'.le] at h7
  simp only [Function.comp, norm_one, mul_one] at h4
  rw [Real.norm_of_nonneg (by positivity)] at h4 ⊢
  have h8 : √(k : ℝ) ^ (2 * j + 4) = (k : ℝ) ^ j * (k : ℝ) ^ 2 := by
    rw [show 2 * j + 4 = 2 * (j + 2) by ring, pow_mul, Real.sq_sqrt h6'.le, pow_add]
  rw [h8] at h4
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h4
  have : Real.exp (-ε * logScale (b ^ k)) ≤ Real.exp (-d * √k) := by
    rw [Real.exp_le_exp, hd]
    nlinarith
  calc _ = (k : ℝ) ^ j * (k : ℝ) ^ 2 * Real.exp (-ε * logScale (b ^ k)) := by ring
    _ ≤ _ := by gcongr

/-- `L(4^{k+1}) ≤ (1 + 1/k) L(4^k)` for `k ≥ 2`. -/
theorem logScale_pow_succ_le {k : ℕ} (hk : 2 ≤ k) :
    logScale ((4 : ℝ) ^ (k + 1)) ≤ (1 + 1 / (k : ℝ)) * logScale ((4 : ℝ) ^ k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (1.38 : ℝ) < Real.log 4 := by
    have := Real.log_two_gt_d9
    linarith [log_four_eq]
  have hv : 1 ≤ Real.log (k * Real.log 4) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have h1 : Real.log ((k + 1 : ℕ) * Real.log 4) ≤
      (1 + 1 / (k : ℝ)) * Real.log (k * Real.log 4) := by
    have : ((k + 1 : ℕ) : ℝ) * Real.log 4 = (1 + 1 / (k : ℝ)) * (k * Real.log 4) := by
      push_cast
      field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / k by positivity)
    have h5 : 0 < 1 / (k : ℝ) := by positivity
    nlinarith
  unfold logScale
  rw [Real.log_pow, Real.log_pow]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ ((k + 1 : ℕ) * Real.log 4) * ((1 + 1 / (k : ℝ)) * Real.log (k * Real.log 4)) := by
        gcongr
    _ = _ := by
        push_cast
        field_simp

/-- The numbers `exp(-ε √(log 4^k log log 4^k))` are summable. -/
theorem summable_exp_neg_mul_logScale {ε : ℝ} (hε : 0 < ε) :
    Summable fun k : ℕ ↦ Real.exp (-ε * logScale ((4 : ℝ) ^ k)) := by
  simpa only [pow_zero, one_mul] using
    summable_pow_mul_exp_neg_mul_logScale (b := 4) (by norm_num) hε 0

end BohnenblustHille
