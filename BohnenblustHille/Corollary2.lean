/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.SidonLower
public import BohnenblustHille.PartialSums

/-!
# Absolute convergence of the Dirichlet series of bounded functions

Corollary 2 of the paper, deduced from Theorem 3 and Lemma 4 as in Section 5.
-/

open Finset Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

private theorem logScale_eq_zero {x : ℝ} (h1 : 1 ≤ x) (hx : x ≤ Real.exp 1) :
    logScale x = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg h1) ?_)
  exact Real.log_nonpos (Real.log_nonneg h1) (by rwa [Real.log_le_iff_le_exp (by linarith)])

private theorem monotoneOn_logScale : MonotoneOn logScale (Set.Ici 1) := by
  intro x hx y _ hxy
  rcases le_total x (Real.exp 1) with h | h
  · rw [logScale_eq_zero hx h]
    exact Real.sqrt_nonneg _
  · have hx0 : 0 < x := (Real.exp_pos 1).trans_le h
    have h1 : 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
    have h2 := Real.log_le_log hx0 hxy
    exact Real.sqrt_le_sqrt (mul_le_mul h2 (Real.log_le_log (by linarith) h2)
      (Real.log_nonneg h1) (by linarith))

/-- `L(x) ≥ √(log x)` for `x ≥ e^e`. -/
private theorem sqrt_log_le_logScale {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    √(Real.log x) ≤ logScale x := by
  have hx0 := (Real.exp_pos _).trans_le hx
  have h1 : Real.exp 1 ≤ Real.log x := by rwa [Real.le_log_iff_exp_le hx0]
  have h2 : 1 ≤ Real.log (Real.log x) := by
    rwa [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)]
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_right ((Real.exp_pos 1).le.trans h1) h2)

private theorem tendsto_logScale_pow {b : ℝ} (hb : 1 < b) :
    Tendsto (fun k : ℕ ↦ logScale (b ^ k)) atTop atTop := by
  have h1 : Tendsto (fun k : ℕ ↦ √(Real.log (b ^ k))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop
    (Real.exp (Real.exp 1))] with k hk
  exact sqrt_log_le_logScale hk

private theorem summable_pow_mul_exp_neg_mul_logScale {b ε : ℝ} (hb : 1 < b) (hε : 0 < ε)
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
private theorem logScale_pow_succ_le {k : ℕ} (hk : 2 ≤ k) :
    logScale ((4 : ℝ) ^ (k + 1)) ≤ (1 + 1 / (k : ℝ)) * logScale ((4 : ℝ) ^ k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith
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

/-- A series with nonnegative terms converges if its blocks `(2^k, 2^{k+1}]` have summable
sums. -/
private theorem summable_of_summable_dyadic {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (h : Summable fun k : ℕ ↦ ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), w n) : Summable w := by
  have key : ∀ K, ∑ n ∈ range (2 ^ K + 1), w n =
      w 0 + w 1 + ∑ k ∈ range K, ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), w n := by
    intro K
    induction K with
    | zero => simp [sum_range_succ]
    | succ K ih =>
      have hle : 2 ^ K + 1 ≤ 2 ^ (K + 1) + 1 :=
        Nat.succ_le_succ (Nat.pow_le_pow_right two_pos K.le_succ)
      have e : Ico (2 ^ K + 1) (2 ^ (K + 1) + 1) = Ioc (2 ^ K) (2 ^ (K + 1)) := by
        ext n
        simp only [mem_Ico, mem_Ioc]
        omega
      rw [← sum_range_add_sum_Ico w hle, ih, e, sum_range_succ _ K, ← add_assoc]
  refine summable_of_sum_range_le (c := w 0 + w 1 + ∑' k, ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)), w n)
    hw fun N ↦ ?_
  calc ∑ n ∈ range N, w n ≤ ∑ n ∈ range (2 ^ N + 1), w n :=
        sum_le_sum_of_subset_of_nonneg
          (range_mono (N.lt_two_pow_self.le.trans (Nat.le_succ _))) fun n _ _ ↦ hw n
    _ ≤ _ := by
        rw [key]
        gcongr
        exact h.sum_le_tsum _ fun k _ ↦ sum_nonneg fun n _ ↦ hw n

private theorem summable_of_nonneg_of_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / √2) {f : ℂ → ℂ}
    {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  set w : ℕ → ℝ := fun n ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  refine summable_of_summable_dyadic hw0 ?_
  set ε : ℝ := (1 / √2 - c) / 2 with hεdef
  have hε : 0 < ε := by
    rw [hεdef]
    linarith
  obtain ⟨C, hC, hL⟩ := lemma4
  have : 0 ≤ halfPlaneSup f := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  set D : ℝ := √2 * C * Real.log 2 * halfPlaneSup f with hD
  have hsum : Summable fun k : ℕ ↦
      D * (((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-ε * logScale ((2 : ℝ) ^ (k + 1)))) :=
    ((summable_nat_add_iff 1).2
      (summable_pow_mul_exp_neg_mul_logScale one_lt_two hε 1)).mul_left D
  refine hsum.of_norm_bounded_eventually_nat ?_
  have hN : Tendsto (fun k : ℕ ↦ 2 ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hN.eventually (eventually_dirichletSidon_le hε)] with k hk
  rw [Real.norm_of_nonneg (sum_nonneg fun n _ ↦ hw0 n)]
  set N : ℕ := 2 ^ (k + 1) with hNdef
  have hNR : (N : ℝ) = (2 : ℝ) ^ (k + 1) := by
    rw [hNdef]
    push_cast
    rfl
  set L := logScale ((2 : ℝ) ^ (k + 1)) with hLdef
  rw [hNR] at hk
  rw [← hLdef] at hk
  set r : ℝ := √((2 : ℝ) ^ k) with hr
  have hr0 : 0 < r := by positivity
  -- on the block, the weight is at most `2^{-k/2} exp (c L(2^{k+1}))`
  have hblock : ∑ n ∈ Ioc (2 ^ k) N, w n ≤
      r⁻¹ * Real.exp (c * L) * ∑ n ∈ Icc 1 N, ‖a n‖ := by
    rw [mul_sum]
    refine (sum_le_sum fun n hn ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (f := fun n ↦
      r⁻¹ * Real.exp (c * L) * ‖a n‖) (fun n hn ↦ ?_) fun n _ _ ↦ by positivity)
    · rw [mem_Ioc] at hn
      have h1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hn.1.le
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        rw [← hNR]
        exact_mod_cast hn.2
      have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ one_le_two).trans h1
      have h3 : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ r⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
        exact inv_anti₀ hr0 (Real.sqrt_le_sqrt h1)
      have h4 : logScale n ≤ L := monotoneOn_logScale hn1 (hn1.trans h2) h2
      calc w n = (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) * ‖a n‖ := by
            simp only [hw]
            ring
        _ ≤ _ := by gcongr
    · rw [mem_Ioc] at hn
      rw [mem_Icc]
      exact ⟨by omega, hn.2⟩
  -- Theorem 3 and Lemma 4
  have hS : ∑ n ∈ Icc 1 N, ‖a n‖ ≤
      (√2 * r * Real.exp ((-(1 / √2) + ε) * L)) * (C * ((k + 1 : ℕ) * Real.log 2) *
        halfPlaneSup f) := by
    have h1 := sum_norm_le_dirichletSidon_mul a N
    have h2 := hL f a h N (by
      rw [hNdef]
      exact Nat.le_self_pow k.succ_ne_zero 2)
    have h3 : Real.log N = (k + 1 : ℕ) * Real.log 2 := by rw [hNR, Real.log_pow]
    have h4 : √((2 : ℝ) ^ (k + 1)) = √2 * r := by
      rw [pow_succ', Real.sqrt_mul zero_le_two]
    rw [h3] at h2
    rw [h4] at hk
    exact h1.trans (mul_le_mul hk h2 (dirichletSup_nonneg a N) (by positivity))
  refine hblock.trans ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_)
  have e : Real.exp (c * L) * Real.exp ((-(1 / √2) + ε) * L) = Real.exp (-ε * L) := by
    rw [← Real.exp_add, hεdef]
    congr 1
    ring
  rw [pow_one, ← e, hD]
  field_simp

/-- **Corollary 2**, first half: if `c < 1/√2`, then
`∑ |a_n| n^{-1/2} exp(c √(log n log log n)) < ∞` for every `∑ a_n n^{-s}` in `ℋ^∞`. -/
theorem summable_of_lt {c : ℝ} (hc : c < 1 / √2) {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  have h0 : 0 < 1 / √2 := by positivity
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_of_nonneg_of_lt (le_max_right c 0) (max_lt hc h0) h)
  have : 0 ≤ logScale n := Real.sqrt_nonneg _
  gcongr
  exact le_max_left c 0

/-- A function of `ℋ^∞` with `∑ a_n n^{-s}` given by polynomials `Q_k` of norm `≤ 1` with
coefficients in the disjoint windows `(4^{k-1}, 4^k]`, and summable weights `e_k`. -/
private theorem exists_isHardyDirichlet_of_blocks {q : ℕ → ℕ → ℂ} {e : ℕ → ℝ}
    (he : ∀ k, 0 ≤ e k) (hes : Summable e)
    (hq : ∀ k n, q k n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k)
    (hq1 : ∀ k, dirichletSup (q k) (4 ^ k) ≤ 1) :
    ∃ f : ℂ → ℂ, IsHardyDirichlet f fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n := by
  set a : ℕ → ℂ := fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n with ha
  have hclog : ∀ k n, q k n ≠ 0 → Nat.clog 4 n = k := by
    intro k n hn
    obtain ⟨h1, h2⟩ := hq k n hn
    cases k with
    | zero =>
      rw [pow_zero] at h2
      exact Nat.clog_of_right_le_one h2 4
    | succ k =>
      rw [pow_succ'] at h1
      exact le_antisymm (Nat.clog_le_of_le_pow h2)
        ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (Nat.lt_of_mul_lt_mul_left h1))
  have ha1 : ∀ n, n ≠ 0 → ‖a n‖ ≤ e (Nat.clog 4 n) := by
    intro n hn
    have h1 : n ∈ Icc 1 (4 ^ Nat.clog 4 n) :=
      mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn, Nat.le_pow_clog (by norm_num) n⟩
    simp only [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he _)]
    exact mul_le_of_le_one_right (he _)
      ((norm_coeff_le_dirichletSup _ h1).trans (hq1 _))
  set f : ℂ → ℂ := fun s ↦ ∑' k, (e k : ℂ) * dirichletPoly (q k) (4 ^ k) s
  have hbound : ∀ (k : ℕ) (s : ℂ), 0 ≤ s.re →
      ‖(e k : ℂ) * dirichletPoly (q k) (4 ^ k) s‖ ≤ e k := fun k s hs ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he _)]
    exact mul_le_of_le_one_right (he _)
      ((norm_dirichletPoly_le_of_re_nonneg _ _ hs).trans (hq1 k))
  have hfs : ∀ s : ℂ, 0 ≤ s.re →
      HasSum (fun k ↦ (e k : ℂ) * dirichletPoly (q k) (4 ^ k) s) (f s) := fun s hs ↦
    (hes.of_norm_bounded fun k ↦ hbound k s hs).hasSum
  have hsplit : ∀ (K : ℕ) (s : ℂ), dirichletPoly a (4 ^ K) s =
      ∑ k ∈ range (K + 1), (e k : ℂ) * dirichletPoly (q k) (4 ^ k) s := by
    intro K s
    have h1 : ∀ k ∈ range (K + 1), (e k : ℂ) * dirichletPoly (q k) (4 ^ k) s =
        ∑ n ∈ Icc 1 (4 ^ K), (e k : ℂ) * (q k n * (n : ℂ) ^ (-s)) := by
      intro k hk
      rw [dirichletPoly, mul_sum]
      refine sum_subset (Icc_subset_Icc_right (Nat.pow_le_pow_right (by norm_num)
        (Nat.lt_succ_iff.1 (mem_range.1 hk)))) fun n hn hn' ↦ ?_
      have : q k n = 0 := by
        by_contra h0
        exact hn' (mem_Icc.2 ⟨(mem_Icc.1 hn).1, (hq k n h0).2⟩)
      rw [this, zero_mul, mul_zero]
    rw [sum_congr rfl h1, sum_comm, dirichletPoly]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [sum_eq_single (Nat.clog 4 n)]
    · simp only [ha, mul_assoc]
    · intro k _ hk
      have : q k n = 0 := by
        by_contra h0
        exact hk (hclog k n h0).symm
      rw [this, zero_mul, mul_zero]
    · intro h0
      refine absurd (mem_range.2 (Nat.lt_succ_of_le ?_)) h0
      exact Nat.clog_le_of_le_pow (mem_Icc.1 hn).2
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨f, ?_, ⟨∑' k, e k, fun s hs ↦ ?_⟩, ⟨1, fun s hs ↦ ?_⟩⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm hes (fun k ↦ ?_) hopen
      fun k s (hs : 0 < s.re) ↦ hbound k s hs.le
    refine Differentiable.differentiableOn (Differentiable.const_mul ?_ _)
    refine Differentiable.fun_sum fun n hn ↦ ?_
    have h0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by
      have := (mem_Icc.1 hn).1
      omega)
    exact (differentiable_id.neg.const_cpow (Or.inl h0)).const_mul _
  · exact tsum_of_norm_bounded hes.hasSum fun k ↦ hbound k s hs.le
  -- the series of `a` converges absolutely for `Re s > 1`
  · have hs0 : 0 ≤ s.re := by linarith
    have habs : Summable fun n : ℕ ↦ a n * (n : ℂ) ^ (-s) := by
      refine Summable.of_norm_bounded_eventually_nat
        ((Real.summable_nat_rpow.2 (neg_lt_neg hs)).mul_left (∑' k, e k)) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
      gcongr
      exact (ha1 n hn.ne').trans (hes.le_tsum _ fun k _ ↦ he k)
    have hpart : ∀ N, dirichletPoly a N s = ∑ n ∈ range (N + 1), a n * (n : ℂ) ^ (-s) := by
      intro N
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot N.succ_pos]
      have h0 : q (Nat.clog 4 0) 0 = 0 := by
        by_contra h0
        have := (hq _ _ h0).1
        rw [mul_zero] at this
        exact Nat.not_lt_zero _ this
      have : a 0 = 0 := by simp only [ha, h0, mul_zero]
      rw [this, zero_mul, zero_add]
      rfl
    have h1 : Tendsto (fun N ↦ dirichletPoly a N s) atTop
        (𝓝 (∑' n, a n * (n : ℂ) ^ (-s))) := by
      simp only [hpart]
      exact habs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun K : ℕ ↦ dirichletPoly a (4 ^ K) s) atTop (𝓝 (f s)) := by
      simp only [hsplit]
      exact (hfs s hs0).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h3 := h1.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4))
    rwa [tendsto_nhds_unique h2 h3]

/-- **Corollary 2**, second half: if `c > 1/√2`, the series diverges for some `∑ a_n n^{-s}` in
`ℋ^∞`. -/
theorem exists_not_summable_of_gt {c : ℝ} (hc : 1 / √2 < c) :
    ∃ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a ∧
      ¬ Summable fun n : ℕ ↦
        ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  set ε : ℝ := (c - 1 / √2) / 4 with hεdef
  have hε : 0 < ε := by
    rw [hεdef]
    linarith
  have hc0 : 0 < c := lt_trans (by positivity) hc
  -- the polynomials of R. de la Bretèche of order `4^k`, `k ≥ k₀`
  have h4 : Tendsto (fun k : ℕ ↦ 4 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    (h4.eventually (eventually_exists_dirichletSup_le_one hε))
  have hex : ∀ k, ∃ b : ℕ → ℂ, (∀ n, b n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k) ∧
      dirichletSup b (4 ^ k) ≤ 1 ∧ (k₀ ≤ k →
        √((4 ^ k : ℕ) : ℝ) * Real.exp (-(1 / √2 + ε) * logScale ((4 ^ k : ℕ) : ℝ)) ≤
          ∑ n ∈ Icc 1 (4 ^ k), ‖b n‖) := by
    intro k
    by_cases hk : k₀ ≤ k
    · obtain ⟨b, h1, h2, h3⟩ := hk₀ k hk
      exact ⟨b, h1, h2, fun _ ↦ h3⟩
    · refine ⟨0, fun n hn ↦ absurd rfl hn, ?_, fun h ↦ absurd h hk⟩
      refine ciSup_le fun t ↦ ?_
      simp [dirichletPoly]
  choose q hq hq1 hqlow using hex
  set e : ℕ → ℝ := fun k ↦ Real.exp (-ε * logScale ((4 : ℝ) ^ k)) with he
  obtain ⟨f, hf⟩ := exists_isHardyDirichlet_of_blocks (q := q) (e := e)
    (fun k ↦ (Real.exp_pos _).le) (summable_exp_neg_mul_logScale hε) hq hq1
  refine ⟨f, _, hf, fun hsum ↦ ?_⟩
  set a : ℕ → ℂ := fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n with ha
  set w : ℕ → ℝ := fun n ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  -- the sum over the block `k + 1` tends to infinity
  have hlow : ∀ᶠ k : ℕ in atTop,
      Real.exp (ε * logScale ((4 : ℝ) ^ (k + 1))) ≤ ∑' n, w n := by
    filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (c / ε)] with k hk hk2 hkc
    refine le_trans ?_ (hsum.sum_le_tsum (Icc 1 (4 ^ (k + 1))) fun n _ ↦ hw0 n)
    have hcast : ((4 ^ (k + 1) : ℕ) : ℝ) = (4 : ℝ) ^ (k + 1) := by
      push_cast
      rfl
    have hlow := hqlow (k + 1) (by omega)
    rw [hcast] at hlow
    set L := logScale ((4 : ℝ) ^ (k + 1)) with hL
    set L' := logScale ((4 : ℝ) ^ k) with hL'
    set r : ℝ := √((4 : ℝ) ^ (k + 1)) with hr
    have hr0 : 0 < r := by positivity
    have hterm : ∀ n ∈ Icc 1 (4 ^ (k + 1)),
        r⁻¹ * Real.exp (c * L') * e (k + 1) * ‖q (k + 1) n‖ ≤ w n := by
      intro n hn
      by_cases h0 : q (k + 1) n = 0
      · rw [h0, norm_zero, mul_zero]
        exact hw0 n
      obtain ⟨h1, h2⟩ := hq _ _ h0
      have h3 : 4 ^ k < n := by
        rw [pow_succ'] at h1
        exact Nat.lt_of_mul_lt_mul_left h1
      have hclog : Nat.clog 4 n = k + 1 := le_antisymm (Nat.clog_le_of_le_pow h2)
        ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 h3)
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
      have h5 : (4 : ℝ) ^ k ≤ n := by exact_mod_cast h3.le
      have h6 : r⁻¹ ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, hr, ← hcast]
        gcongr
      have h7 : L' ≤ logScale n := by
        have h8 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
        exact monotoneOn_logScale h8 (h8.trans h5) h5
      have h9 : ‖a n‖ = e (k + 1) * ‖q (k + 1) n‖ := by
        simp only [ha, hclog, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (show 0 ≤ e (k + 1) from (Real.exp_pos _).le)]
      calc _ = (e (k + 1) * ‖q (k + 1) n‖) * r⁻¹ * Real.exp (c * L') := by ring
        _ ≤ w n := by
          simp only [hw, h9]
          gcongr
    refine le_trans ?_ (sum_le_sum hterm)
    rw [← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
    have h10 : r⁻¹ * Real.exp (c * L') * e (k + 1) * (r * Real.exp (-(1 / √2 + ε) * L)) =
        Real.exp (c * L' - ε * L - (1 / √2 + ε) * L) := by
      rw [show c * L' - ε * L - (1 / √2 + ε) * L = c * L' + -ε * L + -(1 / √2 + ε) * L by ring,
        Real.exp_add, Real.exp_add]
      simp only [he, ← hL]
      field_simp
    rw [h10, Real.exp_le_exp]
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hL0 : 0 ≤ L := Real.sqrt_nonneg _
    have hL'0 : 0 ≤ L' := Real.sqrt_nonneg _
    have h11 : L ≤ (1 + 1 / (k : ℝ)) * L' := logScale_pow_succ_le hk2
    have h12 : c / k ≤ ε := by
      rw [div_le_iff₀ hk0]
      rw [div_le_iff₀ hε] at hkc
      linarith
    have h13 : c * L - c * L' ≤ ε * L := by
      have h14 : L - L' ≤ L / k := by
        have h15 : L' / k ≥ L - L' := by
          have : (1 + 1 / (k : ℝ)) * L' = L' + L' / k := by ring
          linarith
        rcases le_total L' L with h16 | h16
        · exact h15.trans (by gcongr)
        · exact (sub_nonpos.2 h16).trans (by positivity)
      calc c * L - c * L' = c * (L - L') := by ring
        _ ≤ c * (L / k) := by gcongr
        _ = c / k * L := by ring
        _ ≤ ε * L := by gcongr
    have h17 : c = 1 / √2 + 4 * ε := by
      rw [hεdef]
      ring
    have h18 : c * L = 1 / √2 * L + 4 * (ε * L) := by
      rw [h17]
      ring
    linarith
  have htop : Tendsto (fun k : ℕ ↦ Real.exp (ε * logScale ((4 : ℝ) ^ (k + 1)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((tendsto_logScale_pow (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop hε)
  obtain ⟨k, h1, h2⟩ := (hlow.and (htop.eventually_gt_atTop (∑' n, w n))).exists
  exact absurd h1 (not_le.2 h2)

/-- **Corollary 2.** The supremum of the set of real numbers `c` such that
`∑ |a_n| n^{-1/2} exp(c √(log n log log n)) < ∞` for every `∑ a_n n^{-s}` in `ℋ^∞` equals
`1/√2`. -/
theorem corollary2 :
    IsLUB {c : ℝ | ∀ (f : ℂ → ℂ) (a : ℕ → ℂ), IsHardyDirichlet f a →
      Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) *
        Real.exp (c * √(Real.log n * Real.log (Real.log n)))} (1 / √2) := by
  constructor
  · intro c hc
    by_contra h
    obtain ⟨f, a, hf, hn⟩ := exists_not_summable_of_gt (not_le.1 h)
    exact hn (hc f a hf)
  · intro B hB
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨d, hd, hd'⟩ := exists_between hc
    exact hd.trans_le (hB fun f a hf ↦ summable_of_lt hd' hf)

/-- The Dirichlet series of the functions of `ℋ^∞` converge absolutely on the line `Re s = 1/2`. -/
theorem summable_norm_mul_rpow_neg_half {f : ℂ → ℂ} {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    summable_of_lt (c := 0) (by positivity) h

end BohnenblustHille
