/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Partial sums of the Dirichlet series of a bounded function

Lemma 4 of the paper (R. Balasubramanian, B. Calado, H. Queffélec, *The Bohr inequality for ordinary
Dirichlet series*, Lemma 1.1): the partial sums of the series of `f ∈ ℋ^∞` are bounded by
`C log N ‖f‖_∞`. The proof is by convolution on vertical lines with a kernel whose Fourier transform
is equal to `1` on `[-log N, log N]` and to `0` outside `(-log (N+1), log (N+1))`.
-/

open MeasureTheory Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The kernel `(cos (a x) - cos (b x)) / (π (b - a) x²)`, `0 < a < b`. -/
def trapezoidKernel (a b x : ℝ) : ℝ :=
  (Real.cos (a * x) - Real.cos (b * x)) / (Real.pi * (b - a) * x ^ 2)

private theorem abs_cos_sub_cos_le (a b x : ℝ) :
    |Real.cos (a * x) - Real.cos (b * x)| ≤ |b ^ 2 - a ^ 2| / 2 * x ^ 2 := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul]
  have h1 := Real.abs_sin_le_abs (x := (a * x + b * x) / 2)
  have h2 := Real.abs_sin_le_abs (x := (a * x - b * x) / 2)
  have h3 : |b ^ 2 - a ^ 2| / 2 * x ^ 2 =
      |(-2 : ℝ)| * |(a * x + b * x) / 2| * |(a * x - b * x) / 2| := by
    rw [← abs_mul, ← abs_mul, ← abs_of_nonneg (sq_nonneg x), ← abs_two (α := ℝ), ← abs_div,
      ← abs_mul]
    congr 1
    simp only [abs_two]
    ring
  rw [h3]
  gcongr

private theorem abs_cos_sub_cos_le_two (a b x : ℝ) :
    |Real.cos (a * x) - Real.cos (b * x)| ≤ 2 := by
  have := abs_sub (Real.cos (a * x)) (Real.cos (b * x))
  linarith [Real.abs_cos_le_one (a * x), Real.abs_cos_le_one (b * x)]

/-- The kernel is integrable. -/
theorem integrable_trapezoidKernel (a b : ℝ) :
    Integrable (trapezoidKernel a b) := by
  have hmeas : AEStronglyMeasurable (trapezoidKernel a b) volume := by
    unfold trapezoidKernel
    exact Measurable.aestronglyMeasurable (by fun_prop)
  set K : ℝ := (|b ^ 2 - a ^ 2| / 2 + 2) / (Real.pi * |b - a|) with hKdef
  have hK : 0 ≤ K := by positivity
  refine (integrable_inv_one_add_sq.const_mul (2 * K)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  unfold trapezoidKernel
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hK
  rcases eq_or_ne (b - a) 0 with h | h
  · rw [h, mul_zero, zero_mul, div_zero, norm_zero]
    positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have : 0 < |b - a| := abs_pos.2 h
  have h1 := abs_cos_sub_cos_le a b x
  have h2 := abs_cos_sub_cos_le_two a b x
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos hx2, div_le_iff₀ (by positivity)]
  have h3 : 2 * K * (1 + x ^ 2)⁻¹ * (Real.pi * |b - a| * x ^ 2) =
      2 * (|b ^ 2 - a ^ 2| / 2 + 2) * (x ^ 2 / (1 + x ^ 2)) := by
    rw [hKdef]
    field_simp
  rw [h3]
  have hA : 0 ≤ |b ^ 2 - a ^ 2| / 2 := by positivity
  rcases le_total (x ^ 2) 1 with hx1 | hx1
  · have : x ^ 2 / 2 ≤ x ^ 2 / (1 + x ^ 2) := by
      gcongr
      linarith
    nlinarith
  · have : 1 / 2 ≤ x ^ 2 / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    nlinarith

private theorem abs_cos_sub_cos_le_mul {a b x : ℝ} (hab : a < b) (hx : 0 < x) :
    |Real.cos (a * x) - Real.cos (b * x)| ≤ (b - a) * x := by
  refine (Real.abs_cos_sub_cos_le (a * x) (b * x)).trans_eq ?_
  rw [abs_of_nonpos (by nlinarith)]
  ring

private theorem abs_trapezoidKernel_of_pos {a b x : ℝ} (hab : a < b) (hx : 0 < x) :
    |trapezoidKernel a b x| =
      |Real.cos (a * x) - Real.cos (b * x)| / (Real.pi * (b - a) * x ^ 2) := by
  have : 0 < b - a := sub_pos.2 hab
  rw [trapezoidKernel, abs_div, abs_of_pos (a := Real.pi * (b - a) * x ^ 2) (by positivity)]

/-- The integral of `|k|` near the origin, where `|k| ≤ b / π`. -/
private theorem integral_abs_trapezoidKernel_Ioc_zero_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x in Set.Ioc 0 (1 / b), |trapezoidKernel a b x| ≤ 1 / Real.pi := by
  have hb : 0 < b := ha.trans_lt hab
  have : 0 < b - a := sub_pos.2 hab
  have h1b : 0 < 1 / b := by positivity
  have hint := integrable_trapezoidKernel a b
  have : ∫ x in Set.Ioc 0 (1 / b), |trapezoidKernel a b x| ≤
      ∫ _ in Set.Ioc 0 (1 / b), b / Real.pi := by
    refine setIntegral_mono_on hint.abs.integrableOn (integrableOn_const (by simp))
      measurableSet_Ioc fun x hx ↦ ?_
    rw [abs_trapezoidKernel_of_pos hab hx.1,
      div_le_div_iff₀ (by have := hx.1; positivity) Real.pi_pos]
    have h : |Real.cos (a * x) - Real.cos (b * x)| ≤ b * (b - a) * x ^ 2 := by
      refine (abs_cos_sub_cos_le a b x).trans ?_
      have : |b ^ 2 - a ^ 2| / 2 ≤ b * (b - a) := by
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      gcongr
    nlinarith [Real.pi_pos]
  refine this.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le h1b.le]
  field_simp
  ring

/-- The integral of `|k|` on the middle range, where `|k x| ≤ 1 / (π x)`. -/
private theorem integral_abs_trapezoidKernel_Ioc_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x in Set.Ioc (1 / b) (1 / (b - a)), |trapezoidKernel a b x| ≤
      1 / Real.pi * Real.log (b / (b - a)) := by
  have hb : 0 < b := ha.trans_lt hab
  have hd : 0 < b - a := sub_pos.2 hab
  have := Real.pi_pos
  have h1b : 0 < 1 / b := by positivity
  have hle : 1 / b ≤ 1 / (b - a) := one_div_le_one_div_of_le hd (by linarith)
  have hint := integrable_trapezoidKernel a b
  have hii : IntervalIntegrable (fun x : ℝ ↦ 1 / Real.pi * x⁻¹) volume (1 / b) (1 / (b - a)) := by
    refine (intervalIntegrable_inv_iff.2 (Or.inr ?_)).const_mul _
    rw [Set.uIcc_of_le hle]
    exact fun h ↦ absurd h.1 (not_le.2 h1b)
  have : ∫ x in Set.Ioc (1 / b) (1 / (b - a)), |trapezoidKernel a b x| ≤
      ∫ x in Set.Ioc (1 / b) (1 / (b - a)), 1 / Real.pi * x⁻¹ := by
    refine setIntegral_mono_on hint.abs.integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hii) measurableSet_Ioc fun x hx ↦ ?_
    have hx0 := h1b.trans hx.1
    rw [abs_trapezoidKernel_of_pos hab hx0, ← one_div, one_div_mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h := abs_cos_sub_cos_le_mul hab hx0
    calc _ ≤ (b - a) * x * (Real.pi * x) := by gcongr
      _ = _ := by ring
  refine this.trans (le_of_eq ?_)
  rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
    integral_inv_of_pos h1b (by positivity)]
  congr 2
  field_simp

/-- The integral of `|k|` far from the origin, where `|k x| ≤ 2 / (π (b - a) x²)`. -/
private theorem integral_abs_trapezoidKernel_Ioi_le {a b : ℝ} (hab : a < b) :
    ∫ x in Set.Ioi (1 / (b - a)), |trapezoidKernel a b x| ≤ 2 / Real.pi := by
  have : 0 < b - a := sub_pos.2 hab
  have := Real.pi_pos
  have hc : 0 < 1 / (b - a) := by positivity
  have hint := integrable_trapezoidKernel a b
  have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc
  have : ∫ x in Set.Ioi (1 / (b - a)), |trapezoidKernel a b x| ≤
      ∫ x in Set.Ioi (1 / (b - a)), 2 / (Real.pi * (b - a)) * x ^ (-2 : ℝ) := by
    refine setIntegral_mono_on hint.abs.integrableOn (hi.const_mul _) measurableSet_Ioi
      fun x hx ↦ ?_
    have hx0 : 0 < x := hc.trans hx
    rw [abs_trapezoidKernel_of_pos hab hx0, Real.rpow_neg hx0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv, div_div]
    have h := abs_cos_sub_cos_le_two a b x
    push_cast
    gcongr
  refine this.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  field_simp

/-- The L¹ norm of the kernel: `∫ |k| ≤ (2/π) (3 + log (b / (b - a)))`. -/
theorem integral_abs_trapezoidKernel_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ x, |trapezoidKernel a b x| ≤ 2 / Real.pi * (3 + Real.log (b / (b - a))) := by
  have hint := integrable_trapezoidKernel a b
  have hb : 0 < b := ha.trans_lt hab
  have hd : 0 < b - a := sub_pos.2 hab
  have heven : ∀ x, |trapezoidKernel a b x| = (fun y ↦ |trapezoidKernel a b y|) |x| := by
    intro x
    simp only [trapezoidKernel, sq_abs]
    rcases abs_choice x with h | h <;> rw [h]
    simp only [mul_neg, Real.cos_neg]
  rw [integral_congr_ae (ae_of_all _ heven),
    integral_comp_abs (f := fun y ↦ |trapezoidKernel a b y|)]
  have h1b : 0 < 1 / b := by positivity
  have hle : 1 / b ≤ 1 / (b - a) := one_div_le_one_div_of_le hd (by linarith)
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), |trapezoidKernel a b x| =
      (∫ x in Set.Ioc 0 (1 / b), |trapezoidKernel a b x|) +
      ((∫ x in Set.Ioc (1 / b) (1 / (b - a)), |trapezoidKernel a b x|) +
        ∫ x in Set.Ioi (1 / (b - a)), |trapezoidKernel a b x|) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.abs.integrableOn) (hint.abs.integrableOn), Set.Ioc_union_Ioi_eq_Ioi hle,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.abs.integrableOn) (hint.abs.integrableOn), Set.Ioc_union_Ioi_eq_Ioi h1b.le]
  have p1 := integral_abs_trapezoidKernel_Ioc_zero_le ha hab
  have p2 := integral_abs_trapezoidKernel_Ioc_le ha hab
  have p3 := integral_abs_trapezoidKernel_Ioi_le hab
  rw [hsplit]
  have : 2 / Real.pi * (3 + Real.log (b / (b - a))) =
      2 * (1 / Real.pi + (1 / Real.pi * Real.log (b / (b - a)) + 2 / Real.pi)) := by ring
  rw [this]
  gcongr

section Fourier

open Complex FourierTransform

/-- The Fourier transform of the kernel: the trapezoid equal to `1` on `[-a, a]` and to `0`
outside `(-b, b)`. -/
private def trap (a b ξ : ℝ) : ℝ := max 0 (min 1 ((b - |ξ|) / (b - a)))

private theorem trap_continuous (a b : ℝ) : Continuous (trap a b) := by
  unfold trap
  fun_prop

private theorem trap_eq_one {a b ξ : ℝ} (hab : a < b) (h : |ξ| ≤ a) : trap a b ξ = 1 := by
  have : 1 ≤ (b - |ξ|) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [trap, min_eq_left this, max_eq_right zero_le_one]

private theorem trap_eq_zero {a b ξ : ℝ} (hab : a < b) (h : b ≤ |ξ|) : trap a b ξ = 0 := by
  have : (b - |ξ|) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

private theorem trap_eq_mid {a b ξ : ℝ} (hab : a < b) (h : a ≤ |ξ|) (h' : |ξ| ≤ b) :
    trap a b ξ = (b - |ξ|) / (b - a) := by
  have h1 : (b - |ξ|) / (b - a) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : 0 ≤ (b - |ξ|) / (b - a) := div_nonneg (by linarith) (by linarith)
  rw [trap, min_eq_right h1, max_eq_right h2]

/-- The integral of `exp (c v)` against the trapezoid on its right slope. -/
private theorem integral_exp_mul_trap_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {c : ℂ}
    (hc : c ≠ 0) :
    ∫ v in a..b, exp (c * v) * (trap a b v : ℂ) =
      (exp (c * b) / c ^ 2 - (b - a) * exp (c * a) / c - exp (c * a) / c ^ 2) / (b - a) := by
  have hba : ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub]
    exact_mod_cast (sub_pos.2 hab).ne'
  have dexp : ∀ v : ℝ, HasDerivAt (fun v : ℝ ↦ exp (c * v)) (exp (c * v) * c) v := fun v ↦ by
    have := ((hasDerivAt_id (v : ℂ)).const_mul c).cexp.comp_ofReal
    simpa using this
  have did : ∀ v : ℝ, HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 v := fun v ↦
    (hasDerivAt_id (v : ℂ)).comp_ofReal
  have e : ∫ v in a..b, exp (c * v) * (trap a b v : ℂ) =
      ∫ v in a..b, exp (c * v) * ((b - v) / (b - a)) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hv
    have : |v| = v := abs_of_nonneg (ha.trans hv.1)
    have h2 := trap_eq_mid (ξ := v) hab (by linarith [hv.1]) (by linarith [hv.2])
    simp only [h2, this]
    push_cast
    ring
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ ↦ ((b - v) * exp (c * v) / c + exp (c * v) / c ^ 2) / (b - a))]
  · ring
  · intro v _
    have := (((((did v).const_sub (b : ℂ)).mul (dexp v)).div_const c).add
      ((dexp v).div_const (c ^ 2))).div_const ((b : ℂ) - a)
    convert this using 1
    field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integral of `exp (c v)` against the trapezoid. -/
private theorem integral_exp_mul_trap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {c : ℂ}
    (hc : c ≠ 0) :
    ∫ v : ℝ, exp (c * v) * (trap a b v : ℂ) =
      (exp (c * b) + exp (-(c * b)) - exp (c * a) - exp (-(c * a))) / ((b - a) * c ^ 2) := by
  have hba : ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub]
    exact_mod_cast (sub_pos.2 hab).ne'
  have hcont : Continuous fun v : ℝ ↦ exp (c * v) * (trap a b v : ℂ) := by
    have := trap_continuous a b
    fun_prop
  have hsupp : ∀ v ∉ Set.Ioc (-b) b, exp (c * v) * (trap a b v : ℂ) = 0 := by
    intro v hv
    have : b ≤ |v| := by
      by_contra h
      rw [not_le, abs_lt] at h
      exact hv ⟨h.1, h.2.le⟩
    rw [trap_eq_zero hab this, ofReal_zero, mul_zero]
  -- the left slope is the right slope for `-c`, since the trapezoid is even
  have i1 : ∫ v in (-b)..(-a), exp (c * v) * (trap a b v : ℂ) =
      ∫ v in a..b, exp (-c * v) * (trap a b v : ℂ) := by
    rw [← intervalIntegral.integral_comp_neg]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [trap, abs_neg, ofReal_neg, neg_mul, mul_neg]
  have i2 : ∫ v in (-a)..a, exp (c * v) * (trap a b v : ℂ) =
      (exp (c * a) - exp (-(c * a))) / c := by
    have e : ∫ v in (-a)..a, exp (c * v) * (trap a b v : ℂ) = ∫ v in (-a)..a, exp (c * v) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hv
      simp only [trap_eq_one hab (abs_le.2 hv), ofReal_one, mul_one]
    rw [e, integral_exp_mul_complex hc, ofReal_neg, mul_neg]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    ← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -a)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), i1, i2,
    integral_exp_mul_trap_slope ha hab hc, integral_exp_mul_trap_slope ha hab (neg_ne_zero.2 hc)]
  simp only [neg_mul]
  field_simp
  ring

private theorem fourier_trap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (fun v ↦ (trap a b v : ℂ)) w =
      ((2 * Real.pi * trapezoidKernel a b (2 * Real.pi * w) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hc : (-(2 * Real.pi * w) * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hw]
  have h := integral_exp_mul_trap ha hab hc
  have e : ∀ v : ℝ, exp ((-2 * Real.pi * v * w : ℝ) * I) • (trap a b v : ℂ) =
      exp (-(2 * Real.pi * w) * I * v) * (trap a b v : ℂ) := fun v ↦ by
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  simp_rw [e]
  rw [h]
  have hba : ((b : ℂ) - a) ≠ 0 := by
    rw [← ofReal_sub]
    exact_mod_cast (sub_pos.2 hab).ne'
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have cb : ∀ u : ℝ, exp (-(2 * Real.pi * w) * I * u) + exp (-(-(2 * Real.pi * w) * I * u)) =
      2 * cos (u * (2 * Real.pi * w)) := fun u ↦ by
    rw [Complex.cos]
    rw [show (u * (2 * Real.pi * w) : ℂ) * I = -(-(2 * Real.pi * w) * I * u) by ring,
      show -(u * (2 * Real.pi * w) : ℂ) * I = -(2 * Real.pi * w) * I * u by ring]
    ring
  have h2 : exp (-(2 * Real.pi * w) * I * b) + exp (-(-(2 * Real.pi * w) * I * b)) -
      exp (-(2 * Real.pi * w) * I * a) - exp (-(-(2 * Real.pi * w) * I * a)) =
      2 * cos (b * (2 * Real.pi * w)) - 2 * cos (a * (2 * Real.pi * w)) := by
    rw [← cb, ← cb]
    ring
  rw [h2, trapezoidKernel]
  push_cast
  rw [mul_pow (-(2 * (Real.pi : ℂ) * w)) I, I_sq]
  field_simp
  ring

/-- The Fourier transform of the kernel is the trapezoid. -/
private theorem integral_trapezoidKernel_mul_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (ξ : ℝ) :
    ∫ x : ℝ, (trapezoidKernel a b x : ℂ) * exp (-(x * ξ * I)) = trap a b ξ := by
  have hint := integrable_trapezoidKernel a b
  have hpi : 0 < 2 * Real.pi := by positivity
  set T : ℝ → ℂ := fun v ↦ (trap a b v : ℂ) with hTdef
  have hT : Continuous T := by
    have := trap_continuous a b
    fun_prop
  have hTs : HasCompactSupport T := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -b) (b := b)) fun v hv ↦ ?_
    have : b ≤ |v| := by
      by_contra h
      rw [not_le, abs_lt] at h
      exact hv ⟨h.1.le, h.2.le⟩
    simp only [hTdef, trap_eq_zero hab this, ofReal_zero]
  have hae : 𝓕 T =ᵐ[volume]
      fun w ↦ ((2 * Real.pi * trapezoidKernel a b (2 * Real.pi * w) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with w hw
    exact fourier_trap ha hab hw
  have hint' : Integrable (𝓕 T) :=
    (((hint.comp_mul_left' hpi.ne').const_mul (2 * Real.pi)).ofReal (𝕜 := ℂ)).congr hae.symm
  have hinv := congrFun
    (hT.fourierInv_fourier_eq (hT.integrable_of_hasCompactSupport hTs) hint') (-ξ)
  have hev : T (-ξ) = trap a b ξ := by simp only [hTdef, trap, abs_neg]
  rw [hev, Real.fourierInv_eq'] at hinv
  rw [← hinv]
  have hG := Measure.integral_comp_mul_left
    (fun x : ℝ ↦ (trapezoidKernel a b x : ℂ) * exp (-(x * ξ * I))) (2 * Real.pi)
  have e : ∫ v : ℝ, exp ((2 * Real.pi * inner ℝ v (-ξ) : ℝ) * I) • 𝓕 T v =
      ∫ v : ℝ, (2 * Real.pi : ℂ) * ((trapezoidKernel a b (2 * Real.pi * v) : ℂ) *
        exp (-(((2 * Real.pi * v : ℝ) : ℂ) * ξ * I))) := by
    refine integral_congr_ae (hae.mono fun v hv ↦ ?_)
    simp only [hv, smul_eq_mul]
    have : ((2 * Real.pi * inner ℝ v (-ξ) : ℝ) : ℂ) * I =
        -(((2 * Real.pi * v : ℝ) : ℂ) * ξ * I) := by
      simp only [Real.inner_apply]
      push_cast
      ring
    rw [this]
    push_cast
    ring
  rw [e, integral_const_mul, hG, abs_of_pos (inv_pos.2 hpi), Complex.real_smul, ← mul_assoc]
  have h1 : (2 * Real.pi : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = 1 := by
    have : (2 * Real.pi : ℝ) * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ hpi.ne'
    exact_mod_cast this
  rw [h1, one_mul]

end Fourier

/-- The Fourier transform of the kernel is `1` on `[-a, a]`. -/
theorem integral_trapezoidKernel_mul_exp_of_abs_le {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hξ : |ξ| ≤ a) :
    ∫ x : ℝ, (trapezoidKernel a b x : ℂ) * Complex.exp (-(x * ξ * Complex.I)) = 1 := by
  rw [integral_trapezoidKernel_mul_exp ha hab, trap_eq_one hab hξ, Complex.ofReal_one]

/-- The Fourier transform of the kernel is `0` outside `(-b, b)`. -/
theorem integral_trapezoidKernel_mul_exp_of_le_abs {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hξ : b ≤ |ξ|) :
    ∫ x : ℝ, (trapezoidKernel a b x : ℂ) * Complex.exp (-(x * ξ * Complex.I)) = 0 := by
  rw [integral_trapezoidKernel_mul_exp ha hab, trap_eq_zero hab hξ, Complex.ofReal_zero]

/-- The Dirichlet polynomial of order `N` as a sum over `n + 1`, `n < N`. -/
theorem dirichletPoly_eq_sum_range (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    dirichletPoly a N s = ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [dirichletPoly]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, dirichletPoly, dirichletPoly,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]

/-- A Dirichlet polynomial is an entire function. -/
theorem differentiable_dirichletPoly (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (dirichletPoly a N) := by
  have e : dirichletPoly a N =
      fun s ↦ ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) :=
    funext (dirichletPoly_eq_sum_range a N)
  rw [e]
  refine Differentiable.fun_sum fun n _ ↦ ?_
  exact (differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 n.succ_ne_zero))).const_mul _

/-- A Dirichlet series which converges absolutely in the sense of `LSeriesSummable` does so as a
series over `n + 1`. -/
theorem summable_mul_cpow_neg_of_lSeriesSummable {a : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable a s) :
    Summable fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  refine ((summable_nat_add_iff 1).2 h).congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero n.succ_ne_zero, Complex.cpow_neg, div_eq_mul_inv]

/-- If the Dirichlet series of `a` converges at the points of a half-plane, it converges absolutely
in a smaller one. -/
theorem IsHardyDirichlet.exists_summable {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ s : ℂ, σ₁ ≤ s.re →
      Summable (fun n : ℕ ↦ ‖a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖) ∧
      HasSum (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) (f s) := by
  obtain ⟨σ₀, hσ⟩ := h.tendsto
  set r : ℝ := max σ₀ 0 + 1
  have hr0 : σ₀ < r := (le_max_left σ₀ 0).trans_lt (lt_add_one _)
  have hr1 : 0 < r := (le_max_right σ₀ 0).trans_lt (lt_add_one _)
  have hnorm : ∀ (n : ℕ) (s : ℂ), ‖a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ =
      ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re) := fun n s ↦ by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos n.succ_pos, Complex.neg_re]
  -- the terms of the series at the point `r` tend to `0`, hence are bounded
  have hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(r : ℂ)))
      atTop (𝓝 (f r)) := by
    simpa only [dirichletPoly_eq_sum_range] using hσ r (by simpa using hr0)
  have hterm : Tendsto (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(r : ℂ))) atTop (𝓝 0) := by
    have := (hsum.comp (tendsto_add_atTop_nat 1)).sub hsum
    simpa only [Function.comp_def, Finset.sum_range_succ, add_sub_cancel_left, sub_self]
      using this
  obtain ⟨M, hM⟩ := hterm.norm.bddAbove_range
  have hM' : ∀ n : ℕ, ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-r) ≤ M := fun n ↦ by
    have := hM (Set.mem_range_self n)
    rwa [hnorm, Complex.ofReal_re] at this
  refine ⟨r + 2, by linarith, fun s hs ↦ ?_⟩
  have habs : Summable fun n : ℕ ↦ ‖a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ := by
    refine (summable_mul_cpow_neg_of_lSeriesSummable
      (LSeriesSummable_of_le_const_mul_rpow (x := r + 1) (by linarith) ⟨M, fun n hn ↦ ?_⟩)).norm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := hM' m
    rwa [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 m.succ_pos) _),
      ← show r + 1 - 1 = r by ring] at this
  refine ⟨habs, ?_⟩
  have h1 := habs.of_norm.hasSum
  have h2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (f s)) := by
    simpa only [dirichletPoly_eq_sum_range] using hσ s (by linarith)
  rwa [tendsto_nhds_unique h1.tendsto_sum_nat h2] at h1

/-- A function of `ℋ^∞` is bounded by its supremum over the right half-plane. -/
theorem IsHardyDirichlet.norm_le_halfPlaneSup {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a)
    {s : ℂ} (hs : 0 < s.re) : ‖f s‖ ≤ halfPlaneSup f := by
  obtain ⟨M, hM⟩ := h.bounded
  have hb : BddAbove (Set.range fun z : {z : ℂ // 0 < z.re} ↦ ‖f z‖) :=
    ⟨M, Set.forall_mem_range.2 fun z ↦ hM z z.property⟩
  exact le_ciSup hb ⟨s, hs⟩

private theorem continuous_vertical {g : ℂ → ℂ} (hg : ContinuousOn g {s | 0 < s.re}) {s : ℂ}
    (hs : 0 < s.re) : Continuous fun x : ℝ ↦ g (s + x * Complex.I) :=
  hg.comp_continuous (by fun_prop) fun x ↦ by simpa using hs

private theorem integrable_mul_vertical {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a)
    {k : ℝ → ℝ} (hk : Integrable k) {s : ℂ} (hs : 0 < s.re) :
    Integrable fun x : ℝ ↦ (k x : ℂ) * f (s + x * Complex.I) := by
  obtain ⟨M, hM⟩ := h.bounded
  refine hk.ofReal.mul_bdd (c := M)
    (continuous_vertical h.differentiableOn.continuousOn hs).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hM _ ?_)
  simpa using hs

/-- The convolution of `f ∈ ℋ^∞` with an integrable kernel on vertical lines is holomorphic. -/
private theorem differentiableOn_integral_mul_vertical {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : IsHardyDirichlet f a) {k : ℝ → ℝ} (hk : Integrable k) :
    DifferentiableOn ℂ (fun s ↦ ∫ x : ℝ, (k x : ℂ) * f (s + x * Complex.I))
      {s | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  obtain ⟨M, hM⟩ := h.bounded
  set U : Set ℂ := {s | 0 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set ρ : ℝ := s₀.re / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hre : ∀ s ∈ Metric.ball s₀ ρ, ρ < s.re := fun s hs ↦ by
    have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.1 hs)
    rw [Complex.sub_re, abs_lt] at h1
    linarith [h1.1]
  have hderiv : ∀ z : ℂ, ρ < z.re → ‖deriv f z‖ ≤ M / (ρ / 2) := fun z hz ↦ by
    have hsub : Metric.closedBall z (ρ / 2) ⊆ U := fun w hw ↦ by
      have h1 := (Complex.abs_re_le_norm (w - z)).trans (mem_closedBall_iff_norm.1 hw)
      rw [Complex.sub_re, abs_le] at h1
      change 0 < w.re
      linarith [h1.1]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ)
      (h.differentiableOn.diffContOnCl_ball hsub) fun w hw ↦ hM w ?_
    exact hsub (Metric.sphere_subset_closedBall hw)
  have hcf' : ContinuousOn (deriv f) U := (h.differentiableOn.deriv hU).continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℂ) (x : ℝ) ↦ (k x : ℂ) * f (s + x * Complex.I))
    (F' := fun (s : ℂ) (x : ℝ) ↦ (k x : ℂ) * deriv f (s + x * Complex.I))
    (x₀ := s₀) (s := Metric.ball s₀ ρ) (μ := volume) (bound := fun x ↦ ‖k x‖ * (M / (ρ / 2)))
    (Metric.ball_mem_nhds s₀ hρ) ?_ (integrable_mul_vertical h hk hs₀) ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hs₀] with s hs
    exact (integrable_mul_vertical h hk hs).aestronglyMeasurable
  · exact hk.ofReal.aestronglyMeasurable.mul
      (continuous_vertical hcf' hs₀).aestronglyMeasurable
  · refine ae_of_all _ fun x s hs ↦ ?_
    rw [norm_mul, Complex.norm_real]
    gcongr
    exact hderiv _ (by simpa using hre s hs)
  · exact hk.norm.mul_const _
  · refine ae_of_all _ fun x s hs ↦ ?_
    have hmem : s + x * Complex.I ∈ U := by simpa [hUdef] using hρ.trans (hre s hs)
    have hd := (h.differentiableOn.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
    exact (hd.comp_add_const s (x * Complex.I)).const_mul _

/-- The partial sums as a convolution, far to the right: here the series of `f` converges
absolutely and can be integrated term by term. -/
private theorem dirichletPoly_eq_integral_of_summable {f : ℂ → ℂ} {a : ℕ → ℂ} {N : ℕ}
    (hN : 1 ≤ N) {s : ℂ}
    (habs : Summable fun n : ℕ ↦ ‖a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖)
    (hf : ∀ x : ℝ, HasSum (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(s + x * Complex.I)))
      (f (s + x * Complex.I))) :
    dirichletPoly a N s = ∫ x : ℝ,
      (trapezoidKernel (Real.log N) (Real.log (N + 1)) x : ℂ) * f (s + x * Complex.I) := by
  set k := trapezoidKernel (Real.log N) (Real.log (N + 1)) with hk
  have hkint : Integrable k := integrable_trapezoidKernel _ _
  set c : ℕ → ℂ := fun n ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)
  set F : ℕ → ℝ → ℂ := fun n x ↦
    c n * ((k x : ℂ) * Complex.exp (-(x * Real.log (n + 1 : ℕ) * Complex.I))) with hF
  have hexp : ∀ (n : ℕ) (x : ℝ), a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-(s + x * Complex.I)) =
      c n * Complex.exp (-(x * Real.log (n + 1 : ℕ) * Complex.I)) := fun n x ↦ by
    have h0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    rw [neg_add, Complex.cpow_add _ _ h0, ← mul_assoc, Complex.cpow_def_of_ne_zero h0 (-(x * _)),
      Complex.natCast_log]
    congr 2
    ring
  have hFnorm : ∀ (n : ℕ) (x : ℝ), ‖F n x‖ = ‖c n‖ * ‖k x‖ := fun n x ↦ by
    have : -((x : ℂ) * Real.log (n + 1 : ℕ) * Complex.I) =
        ((-(x * Real.log (n + 1 : ℕ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [hF, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hFint : ∀ n, Integrable (F n) := fun n ↦ by
    refine (hkint.ofReal.mul_bdd (c := 1) (g := fun x : ℝ ↦
      Complex.exp (-(x * Real.log (n + 1 : ℕ) * Complex.I)))
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)).const_mul (c n)
    rw [Complex.norm_exp]
    simp
  have hsum := hasSum_integral_of_summable_integral_norm hFint (by
    simp only [hFnorm, integral_const_mul]
    exact habs.mul_right _)
  have htsum : ∀ x : ℝ, ∑' n, F n x = (k x : ℂ) * f (s + x * Complex.I) := fun x ↦ by
    rw [← ((hf x).mul_left (k x : ℂ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [hexp]
    simp only [hF]
    ring
  simp only [htsum] at hsum
  have hab : Real.log N < Real.log (N + 1) :=
    Real.log_lt_log (by exact_mod_cast hN) (lt_add_one _)
  have hval : ∀ n, ∫ x, F n x = if n ∈ Finset.range N then c n else 0 := fun n ↦ by
    have h0 : 0 ≤ Real.log (n + 1 : ℕ) := Real.log_natCast_nonneg _
    simp only [hF, integral_const_mul, hk, Finset.mem_range]
    split_ifs with hn
    · rw [integral_trapezoidKernel_mul_exp_of_abs_le (Real.log_natCast_nonneg N) hab, mul_one]
      rw [abs_of_nonneg h0]
      exact Real.log_le_log (Nat.cast_pos.2 n.succ_pos) (by exact_mod_cast hn)
    · rw [integral_trapezoidKernel_mul_exp_of_le_abs (Real.log_natCast_nonneg N) hab, mul_zero]
      rw [abs_of_nonneg h0]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ (not_lt.1 hn)
  simp only [hval] at hsum
  have hfin : HasSum (fun n ↦ if n ∈ Finset.range N then c n else 0)
      (∑ n ∈ Finset.range N, c n) := by
    have := hasSum_sum_of_ne_finset_zero (s := Finset.range N)
      (f := fun n ↦ if n ∈ Finset.range N then c n else 0) (L := .unconditional ℕ)
      fun n hn ↦ ite_eq_right hn
    rwa [Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn] at this
  rw [dirichletPoly_eq_sum_range]
  exact hfin.unique hsum

/-- The partial sums as a convolution on the vertical line through `s`, `Re s > 0`. -/
theorem IsHardyDirichlet.dirichletPoly_eq_integral {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : IsHardyDirichlet f a) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    dirichletPoly a N s = ∫ x : ℝ,
      (trapezoidKernel (Real.log N) (Real.log (N + 1)) x : ℂ) * f (s + x * Complex.I) := by
  obtain ⟨σ₁, hσ₁, hsum⟩ := h.exists_summable
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen {s : ℂ | σ₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 := (differentiable_dirichletPoly a N).differentiableOn.analyticOnNhd hU
  have h2 := (differentiableOn_integral_mul_vertical h
    (integrable_trapezoidKernel (Real.log N) (Real.log (N + 1)))).analyticOnNhd hU
  have hz : ((σ₁ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ₁ < s.re} := by
    rw [Set.mem_ofPred_eq, Complex.ofReal_re]
    exact lt_add_one σ₁
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := ((σ₁ + 1 : ℝ) : ℂ)) (hσ₁.trans (by simp)) ?_ hs
  filter_upwards [hV.mem_nhds hz] with z (hz : σ₁ < z.re)
  refine dirichletPoly_eq_integral_of_summable hN (hsum z hz.le).1 fun x ↦ (hsum _ ?_).2
  simpa using hz.le

/-- The L¹ norm of the kernel used for the partial sum of order `N` is at most `C log N`. -/
private theorem two_div_pi_mul_le_log {N : ℕ} (hN : 2 ≤ N) :
    2 / Real.pi * (3 + Real.log (Real.log (N + 1) / (Real.log (N + 1) - Real.log N))) ≤
      2 / Real.pi * (3 / Real.log 2 + 4) * Real.log N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos hN'
  have h1 : 1 / ((N : ℝ) + 1) ≤ Real.log (N + 1) - Real.log N := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (N + 1) / N by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have h2 : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
  have h3 : Real.log (N + 1) / (Real.log (N + 1) - Real.log N) ≤ ((N : ℝ) + 1) * (N + 1) := by
    have h0 : 0 < 1 / ((N : ℝ) + 1) := by positivity
    rw [div_le_iff₀ (h0.trans_le h1)]
    have h4 := Real.log_le_self (show (0 : ℝ) ≤ N + 1 by positivity)
    calc _ ≤ ((N : ℝ) + 1) := h4
      _ = ((N : ℝ) + 1) * (N + 1) * (1 / (N + 1)) := by field_simp
      _ ≤ _ := by gcongr
  have h5 : Real.log (Real.log (N + 1) / (Real.log (N + 1) - Real.log N)) ≤ 4 * Real.log N := by
    have hpos : 0 < Real.log ((N : ℝ) + 1) / (Real.log (N + 1) - Real.log N) :=
      div_pos h2 (lt_of_lt_of_le (by positivity) h1)
    refine (Real.log_le_log hpos h3).trans ?_
    rw [show 4 * Real.log N = Real.log ((N : ℝ) ^ 2 * N ^ 2) by
      rw [← pow_add, Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have : (N : ℝ) + 1 ≤ N ^ 2 := by nlinarith
    gcongr
  have h6 : (3 : ℝ) ≤ 3 / Real.log 2 * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  rw [mul_assoc]
  gcongr
  linarith

/-- **Lemma 4** (Balasubramanian, Calado, Queffélec). There is an absolute constant `C` such that
`‖∑_{n ≤ N} a_n n^{-s}‖_∞ ≤ C log N sup_{Re s > 0} |f(s)|` for every `f = ∑ a_n n^{-s}` in `ℋ^∞` and
every `N ≥ 2`. -/
theorem lemma4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a → ∀ N : ℕ, 2 ≤ N →
      dirichletSup a N ≤ C * Real.log N * halfPlaneSup f := by
  refine ⟨2 / Real.pi * (3 / Real.log 2 + 4), ?_, fun f a h N hN ↦ ?_⟩
  · have := Real.log_pos one_lt_two
    positivity
  have hM : 0 ≤ halfPlaneSup f := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hab : Real.log N < Real.log (N + 1) :=
    Real.log_lt_log (Nat.cast_pos.2 (by omega)) (lt_add_one _)
  set k := trapezoidKernel (Real.log N) (Real.log (N + 1))
  have hkint : Integrable k := integrable_trapezoidKernel _ _
  have hk1 : ∫ x, |k x| ≤ 2 / Real.pi * (3 / Real.log 2 + 4) * Real.log N :=
    (integral_abs_trapezoidKernel_le (Real.log_natCast_nonneg N) hab).trans
      (two_div_pi_mul_le_log hN)
  have hbound : ∀ s : ℂ, 0 < s.re →
      ‖dirichletPoly a N s‖ ≤ 2 / Real.pi * (3 / Real.log 2 + 4) * Real.log N * halfPlaneSup f := by
    intro s hs
    rw [h.dirichletPoly_eq_integral (by omega) hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk1 hM)
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hkint.abs.mul_const _) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.norm_le_halfPlaneSup (by simpa using hs)) (abs_nonneg _)
  refine ciSup_le fun t ↦ ?_
  have hcont : Continuous fun σ : ℝ ↦ ‖dirichletPoly a N (σ + t * Complex.I)‖ :=
    ((differentiable_dirichletPoly a N).continuous.comp (by fun_prop)).norm
  have hlim : Tendsto (fun σ : ℝ ↦ ‖dirichletPoly a N (σ + t * Complex.I)‖) (𝓝[>] 0)
      (𝓝 ‖dirichletPoly a N (t * Complex.I)‖) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ hbound _ ?_)
  simpa using hσ

end BohnenblustHille
