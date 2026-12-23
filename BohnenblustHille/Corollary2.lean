/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.SidonLower
public import BohnenblustHille.PartialSums
public import BohnenblustHille.LogScale

/-!
# Absolute convergence of the Dirichlet series of bounded functions

Corollary 2 of the paper, deduced from Theorem 3 and Lemma 4 as in Section 5. For `c < 1/√2` the
series is cut into the dyadic blocks `(2^k, 2^{k+1}]`, each bounded with the upper estimate of
Theorem 3 and Lemma 4. For `c > 1/√2` the polynomials of R. de la Bretèche of the orders `4^k`,
which have their coefficients in disjoint windows, are added with summable weights.
-/

open Finset Filter Topology

@[expose] public noncomputable section

namespace BohnenblustHille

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

/-- On the block `(2^k, 2^{k+1}]` the weight `n^{-1/2} exp (c L(n))` is at most
`2^{-k/2} exp (c L(2^{k+1}))`. -/
private theorem sum_dyadic_block_le {c : ℝ} (hc0 : 0 ≤ c) (a : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ Ioc (2 ^ k) (2 ^ (k + 1)),
        ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) ≤
      (√((2 : ℝ) ^ k))⁻¹ * Real.exp (c * logScale ((2 : ℝ) ^ (k + 1))) *
        ∑ n ∈ Icc 1 (2 ^ (k + 1)), ‖a n‖ := by
  set r : ℝ := √((2 : ℝ) ^ k)
  have hr0 : 0 < r := by positivity
  set L := logScale ((2 : ℝ) ^ (k + 1))
  rw [mul_sum]
  refine (sum_le_sum fun n hn ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (f := fun n ↦
    r⁻¹ * Real.exp (c * L) * ‖a n‖) (fun n hn ↦ ?_) fun n _ _ ↦ by positivity)
  · rw [mem_Ioc] at hn
    have h1 : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hn.1.le
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hn.2
    have hn1 : (1 : ℝ) ≤ n := (one_le_pow₀ one_le_two).trans h1
    have h3 : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ r⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
      exact inv_anti₀ hr0 (Real.sqrt_le_sqrt h1)
    have h4 : logScale n ≤ L := monotoneOn_logScale hn1 (hn1.trans h2) h2
    calc _ = (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) * ‖a n‖ := by ring
      _ ≤ _ := by gcongr
  · rw [mem_Ioc] at hn
    rw [mem_Icc]
    exact ⟨by omega, hn.2⟩

private theorem summable_of_nonneg_of_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / √2) {f : ℂ → ℂ}
    {a : ℕ → ℂ} (h : IsHardyDirichlet f a) :
    Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  set w : ℕ → ℝ := fun n ↦ ‖a n‖ * (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n)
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
  have hNR : (N : ℝ) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast hNdef
  set L := logScale ((2 : ℝ) ^ (k + 1)) with hLdef
  rw [hNR, ← hLdef] at hk
  set r : ℝ := √((2 : ℝ) ^ k) with hr
  have hr0 : 0 < r := by positivity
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
  refine (sum_dyadic_block_le hc0 a k).trans
    ((mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_)
  have e : Real.exp (c * L) * Real.exp ((-(1 / √2) + ε) * L) = Real.exp (-ε * L) := by
    rw [← Real.exp_add, hεdef]
    congr 1
    ring
  rw [← hr, ← hLdef, pow_one, ← e, hD]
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

/-- The integers of the window `(4^{k-1}, 4^k]` have `⌈log₄ n⌉ = k`. -/
private theorem clog_four_eq {k n : ℕ} (h1 : 4 ^ k < 4 * n) (h2 : n ≤ 4 ^ k) :
    Nat.clog 4 n = k := by
  cases k with
  | zero =>
    rw [pow_zero] at h2
    exact Nat.clog_of_right_le_one h2 4
  | succ k =>
    rw [pow_succ'] at h1
    exact le_antisymm (Nat.clog_le_of_le_pow h2)
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (Nat.lt_of_mul_lt_mul_left h1))

/-- The partial sum of order `4^K` of the series made of the blocks `e_k q_k` is the sum of the
first `K + 1` blocks. -/
private theorem dirichletPoly_four_pow_eq_sum_blocks {q : ℕ → ℕ → ℂ} (e : ℕ → ℝ)
    (hq : ∀ k n, q k n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k) (K : ℕ) (s : ℂ) :
    dirichletPoly (fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n) (4 ^ K) s =
      ∑ k ∈ range (K + 1), (e k : ℂ) * dirichletPoly (q k) (4 ^ k) s := by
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
  · simp only [mul_assoc]
  · intro k _ hk
    have : q k n = 0 := by
      by_contra h0
      exact hk (clog_four_eq (hq k n h0).1 (hq k n h0).2).symm
    rw [this, zero_mul, mul_zero]
  · intro h0
    refine absurd (mem_range.2 (Nat.lt_succ_of_le ?_)) h0
    exact Nat.clog_le_of_le_pow (mem_Icc.1 hn).2

/-- The partial sums of a Dirichlet series with bounded coefficients converge for `Re s > 1`. -/
private theorem exists_tendsto_dirichletPoly_of_norm_le {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, n ≠ 0 → ‖a n‖ ≤ C) {s : ℂ} (hs : 1 < s.re) :
    ∃ l, Tendsto (fun N ↦ dirichletPoly a N s) atTop (𝓝 l) := by
  have h := summable_mul_cpow_neg_of_lSeriesSummable
    (LSeriesSummable_of_bounded_of_one_lt_re ha hs)
  exact ⟨_, by simpa only [dirichletPoly_eq_sum_range] using h.hasSum.tendsto_sum_nat⟩

/-- A function of `ℋ^∞` with `∑ a_n n^{-s}` given by polynomials `Q_k` of norm `≤ 1` with
coefficients in the disjoint windows `(4^{k-1}, 4^k]`, and summable weights `e_k`. -/
private theorem exists_isHardyDirichlet_of_blocks {q : ℕ → ℕ → ℂ} {e : ℕ → ℝ}
    (he : ∀ k, 0 ≤ e k) (hes : Summable e)
    (hq : ∀ k n, q k n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k)
    (hq1 : ∀ k, dirichletSup (q k) (4 ^ k) ≤ 1) :
    ∃ f : ℂ → ℂ, IsHardyDirichlet f fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n := by
  set a : ℕ → ℂ := fun n ↦ e (Nat.clog 4 n) * q (Nat.clog 4 n) n with ha
  have ha1 : ∀ n, n ≠ 0 → ‖a n‖ ≤ ∑' k, e k := by
    intro n hn
    have h1 : n ∈ Icc 1 (4 ^ Nat.clog 4 n) :=
      mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn, Nat.le_pow_clog (by norm_num) n⟩
    refine le_trans ?_ (hes.le_tsum (Nat.clog 4 n) fun k _ ↦ he k)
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
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨f, ?_, ⟨∑' k, e k, fun s hs ↦ ?_⟩, ⟨1, fun s hs ↦ ?_⟩⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hes
      (fun k ↦ ((differentiable_dirichletPoly _ _).const_mul _).differentiableOn) hopen
      fun k s (hs : 0 < s.re) ↦ hbound k s hs.le
  · exact tsum_of_norm_bounded hes.hasSum fun k ↦ hbound k s hs.le
  -- the series of `a` converges for `Re s > 1`, and its partial sums of order `4^K` tend to `f s`
  · obtain ⟨l, h1⟩ := exists_tendsto_dirichletPoly_of_norm_le ha1 hs
    have h2 : Tendsto (fun K : ℕ ↦ dirichletPoly a (4 ^ K) s) atTop (𝓝 (f s)) := by
      simp only [ha, dirichletPoly_four_pow_eq_sum_blocks e hq]
      exact (hfs s (by linarith)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h3 := h1.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4))
    rwa [tendsto_nhds_unique h2 h3]

/-- The polynomials of R. de la Bretèche of the orders `4^k`, completed by `0` for small `k`. -/
private theorem exists_blocks {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ → ℕ → ℂ, (∀ k n, q k n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k) ∧
      (∀ k, dirichletSup (q k) (4 ^ k) ≤ 1) ∧ ∀ᶠ k : ℕ in atTop,
        √((4 : ℝ) ^ k) * Real.exp (-(1 / √2 + ε) * logScale ((4 : ℝ) ^ k)) ≤
          ∑ n ∈ Icc 1 (4 ^ k), ‖q k n‖ := by
  have h4 : Tendsto (fun k : ℕ ↦ 4 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
    (h4.eventually (eventually_exists_dirichletSup_le_one hε))
  have hex : ∀ k, ∃ b : ℕ → ℂ, (∀ n, b n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k) ∧
      dirichletSup b (4 ^ k) ≤ 1 ∧ (k₀ ≤ k →
        √((4 : ℝ) ^ k) * Real.exp (-(1 / √2 + ε) * logScale ((4 : ℝ) ^ k)) ≤
          ∑ n ∈ Icc 1 (4 ^ k), ‖b n‖) := by
    intro k
    by_cases hk : k₀ ≤ k
    · obtain ⟨b, h1, h2, h3⟩ := hk₀ k hk
      exact ⟨b, h1, h2, fun _ ↦ by exact_mod_cast h3⟩
    · refine ⟨0, fun n hn ↦ absurd rfl hn, ?_, fun h ↦ absurd h hk⟩
      refine ciSup_le fun t ↦ ?_
      simp [dirichletPoly]
  choose q hq hq1 hqlow using hex
  exact ⟨q, hq, hq1, eventually_atTop.2 ⟨k₀, hqlow⟩⟩

/-- The increment of `c L(4^k)` is at most `ε L(4^{k+1})` when `c ≤ ε k`. -/
private theorem mul_logScale_four_pow_sub_le {c ε : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 2 ≤ k)
    (hkc : c ≤ ε * k) :
    c * logScale ((4 : ℝ) ^ (k + 1)) - c * logScale ((4 : ℝ) ^ k) ≤
      ε * logScale ((4 : ℝ) ^ (k + 1)) := by
  set L := logScale ((4 : ℝ) ^ (k + 1))
  set L' := logScale ((4 : ℝ) ^ k)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hL0 : 0 ≤ L := logScale_nonneg _
  have h11 : L ≤ (1 + 1 / (k : ℝ)) * L' := logScale_pow_succ_le hk
  have h12 : c / k ≤ ε := (div_le_iff₀ hk0).2 hkc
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

/-- On the block `(4^k, 4^{k+1}]` the weight `n^{-1/2} exp (c L(n))` is at least
`4^{-(k+1)/2} exp (c L(4^k))`. -/
private theorem le_sum_block {c : ℝ} (hc : 0 ≤ c) {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k)
    {q : ℕ → ℕ → ℂ} (hq : ∀ k n, q k n ≠ 0 → 4 ^ k < 4 * n ∧ n ≤ 4 ^ k) (k : ℕ) :
    (√((4 : ℝ) ^ (k + 1)))⁻¹ * Real.exp (c * logScale ((4 : ℝ) ^ k)) * e (k + 1) *
        ∑ n ∈ Icc 1 (4 ^ (k + 1)), ‖q (k + 1) n‖ ≤
      ∑ n ∈ Icc 1 (4 ^ (k + 1)), ‖(e (Nat.clog 4 n) : ℂ) * q (Nat.clog 4 n) n‖ *
        (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n) := by
  rw [mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  by_cases h0 : q (k + 1) n = 0
  · rw [h0, norm_zero, mul_zero]
    positivity
  obtain ⟨h1, h2⟩ := hq _ _ h0
  have h3 : 4 ^ k < n := by
    rw [pow_succ'] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
  have h5 : (4 : ℝ) ^ k ≤ n := by exact_mod_cast h3.le
  have h6 : (√((4 : ℝ) ^ (k + 1)))⁻¹ ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
    gcongr
    exact_mod_cast h2
  have h7 : logScale ((4 : ℝ) ^ k) ≤ logScale n := by
    have h8 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    exact monotoneOn_logScale h8 (h8.trans h5) h5
  rw [clog_four_eq h1 h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he _)]
  calc _ = (e (k + 1) * ‖q (k + 1) n‖) * (√((4 : ℝ) ^ (k + 1)))⁻¹ *
        Real.exp (c * logScale ((4 : ℝ) ^ k)) := by ring
    _ ≤ _ := by
      have := he (k + 1)
      gcongr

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
  obtain ⟨q, hq, hq1, hqlow⟩ := exists_blocks hε
  set e : ℕ → ℝ := fun k ↦ Real.exp (-ε * logScale ((4 : ℝ) ^ k)) with he
  have he0 : ∀ k, 0 ≤ e k := fun k ↦ (Real.exp_pos _).le
  obtain ⟨f, hf⟩ := exists_isHardyDirichlet_of_blocks (q := q) (e := e)
    he0 (summable_exp_neg_mul_logScale hε) hq hq1
  refine ⟨f, _, hf, fun hsum ↦ ?_⟩
  set w : ℕ → ℝ := fun n ↦ ‖(e (Nat.clog 4 n) : ℂ) * q (Nat.clog 4 n) n‖ *
    (n : ℝ) ^ (-(1 / 2) : ℝ) * Real.exp (c * logScale n)
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by positivity
  -- the sum over the block `k + 1` tends to infinity
  have hlow : ∀ᶠ k : ℕ in atTop,
      Real.exp (ε * logScale ((4 : ℝ) ^ (k + 1))) ≤ ∑' n, w n := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hqlow, eventually_ge_atTop 2,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (c / ε)] with k hlow hk2 hkc
    refine le_trans ?_ (hsum.sum_le_tsum (Icc 1 (4 ^ (k + 1))) fun n _ ↦ hw0 n)
    refine le_trans ?_ (le_sum_block hc0.le he0 hq k)
    set L := logScale ((4 : ℝ) ^ (k + 1)) with hL
    set L' := logScale ((4 : ℝ) ^ k)
    set r : ℝ := √((4 : ℝ) ^ (k + 1))
    have hr0 : 0 < r := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (by positivity) (he0 (k + 1))))
    have h10 : r⁻¹ * Real.exp (c * L') * e (k + 1) * (r * Real.exp (-(1 / √2 + ε) * L)) =
        Real.exp (c * L' - ε * L - (1 / √2 + ε) * L) := by
      rw [show c * L' - ε * L - (1 / √2 + ε) * L = c * L' + -ε * L + -(1 / √2 + ε) * L by ring,
        Real.exp_add, Real.exp_add]
      simp only [he, ← hL]
      field_simp
    rw [h10, Real.exp_le_exp]
    have h13 : c * L - c * L' ≤ ε * L :=
      mul_logScale_four_pow_sub_le hc0.le hk2 ((div_le_iff₀' hε).1 hkc)
    have h18 : c * L = 1 / √2 * L + 4 * (ε * L) := by
      rw [show c = 1 / √2 + 4 * ε by rw [hεdef]; ring]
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
