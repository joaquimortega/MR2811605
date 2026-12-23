/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.NumberTheory.Chebyshev.Mertens.Basic

/-!
# Primes and smooth numbers

The counting arguments for the proof of Theorem 3 of the paper (Section 3): estimates for sums
over primes, from Mertens' theorems, and for the number of integers with restricted prime factors.
The number of `y`-smooth integers in `(x/4, x]` is bounded below by induction, multiplying by primes
`p ∈ (z, y]` and counting twice; the number of integers without small prime factors and with `m`
prime factors is bounded above by Rankin's method and an Euler product; the number of integers with
only small prime factors is bounded by counting exponent vectors.
-/

open Finset Filter
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `∑_{p ≤ N} 1/p ≤ C (1 + log log N)` for `N ≥ 3`. -/
theorem exists_sum_primes_one_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ) ≤ C * (1 + Real.log (Real.log N)) := by
  obtain ⟨B, hB⟩ := Chebyshev.exists_abs_sum_primesLE_one_div_sub_log_log_sub_le
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + |B| + 2 * (Real.log 4 + 4), by positivity, fun N hN ↦ ?_⟩
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h := hB N (by linarith)
  rw [Nat.floor_natCast] at h
  have h1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg h1
  have h3 : 2 * (Real.log 4 + 4) / Real.log N ≤ 2 * (Real.log 4 + 4) :=
    div_le_self (by positivity) h1
  have h5 := (abs_le.1 h).2
  have h6 := le_abs_self B
  have h7 : 0 ≤ (|B| + 2 * (Real.log 4 + 4)) * Real.log (Real.log N) := by positivity
  nlinarith

/-- For `0 < δ < 1` and `y` large, `∑_{y^{1-δ} < p ≤ y} 1/p ≥ δ/2`. -/
theorem eventually_le_sum_primes_one_div {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ y : ℝ in atTop,
      δ / 2 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊ with (y ^ (1 - δ) < ((p : ℕ) : ℝ)), 1 / (p : ℝ) := by
  set C := 2 * (Real.log 4 + 4)
  have hlog : ∀ᶠ y : ℝ in atTop, 2 * C / δ ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hlog, eventually_gt_atTop 1] with y h1 hy
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have h := Chebyshev.abs_sum_primesLE_filter_gt_log_div_sub_log_div_le (y := y ^ (1 - δ)) (x := y)
    (Real.one_le_rpow hy.le (by linarith)) (Real.rpow_le_self_of_one_le hy.le (by linarith))
  rw [Real.log_div hy0.ne' (by positivity), Real.log_rpow hy0] at h
  have h2 := (abs_le.1 h).1
  have h3 : (∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ y ^ (1 - δ) < (p : ℝ)),
      Real.log p / p) ≤ Real.log y *
      ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ y ^ (1 - δ) < (p : ℝ)), 1 / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mem_filter, Nat.mem_primesLE] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).1 hp.1.1
    rw [mul_one_div]
    gcongr
  rw [div_le_iff₀ hδ] at h1
  have h4 : Real.log y * (δ / 2) ≤ Real.log y * _ := le_trans (by linarith) h3
  exact le_of_mul_le_mul_left h4 hly

/-- The `y`-smooth integers in `(x/4, x]`. -/
def smoothWindow (x y : ℝ) : Finset ℕ :=
  {n ∈ Icc 1 ⌊x⌋₊ | x / 4 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y}

private lemma mem_smoothWindow {x y : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ smoothWindow x y ↔
      1 ≤ n ∧ (n : ℝ) ≤ x ∧ x / 4 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y := by
  simp only [smoothWindow, mem_filter, mem_Icc, Nat.le_floor_iff hx, and_assoc]

/-- The case `x ≤ y`: every integer in `(x/4, x]` is `y`-smooth. -/
private lemma div_four_le_card_smoothWindow {x y : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    x / 4 ≤ (smoothWindow x y).card := by
  have hx0 : 0 ≤ x := by linarith
  have hsub : Ioc ⌊x / 4⌋₊ ⌊x⌋₊ ⊆ smoothWindow x y := by
    intro n hn
    rw [mem_Ioc] at hn
    have h1 : x / 4 < n := (Nat.floor_lt (by positivity)).1 hn.1
    have h2 : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 hn.2
    refine (mem_smoothWindow hx0).2 ⟨by omega, h2, h1, fun p hp ↦ ?_⟩
    have : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primeFactors hp
    linarith
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have hc' : ((⌊x⌋₊ - ⌊x / 4⌋₊ : ℕ) : ℝ) ≤ (smoothWindow x y).card := by exact_mod_cast hc
  refine le_trans ?_ hc'
  rw [Nat.cast_sub (Nat.floor_le_floor (by linarith))]
  rcases lt_or_ge x 2 with h | h
  · have h4 : ⌊x / 4⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    have h5 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx1
    rw [h4]; push_cast; linarith
  · have h4 := Nat.floor_le (show 0 ≤ x / 4 by positivity)
    have h5 := Nat.lt_floor_add_one x
    linarith

/-- An integer `n ≤ X` has at most `K ≥ log X / log z` distinct prime factors larger than `z`. -/
private lemma card_le_of_forall_lt_primeFactors {z X K : ℝ} (hz : 1 < z)
    (hKX : Real.log X ≤ K * Real.log z) {n : ℕ} (hn : 1 ≤ n) (hnX : (n : ℝ) ≤ X) (S : Finset ℕ)
    (hS : ∀ p ∈ S, z < (p : ℝ) ∧ p ∈ n.primeFactors) : (S.card : ℝ) ≤ K := by
  have h1 : z ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun p hp ↦ (hS p hp).1.le
  have h2 : ∏ p ∈ S, p ≤ n :=
    Nat.le_of_dvd hn ((prod_dvd_prod_of_subset _ _ _ fun p hp ↦ (hS p hp).2).trans
      (Nat.prod_primeFactors_dvd n))
  have h3 : z ^ S.card ≤ X := by
    refine h1.trans (le_trans ?_ hnX)
    rw [← Nat.cast_prod]
    exact_mod_cast h2
  have hlz := Real.log_pos hz
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  exact le_of_mul_le_mul_right (h4.trans hKX) hlz

/-- `n ↦ p n` maps the `y`-smooth integers of `(x/(4p), x/p]` to multiples of `p` among those of
`(x/4, x]`, for a prime `p ≤ y`. -/
private lemma card_smoothWindow_div_le {x y : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime)
    (hpy : (p : ℝ) ≤ y) :
    (smoothWindow (x / p) y).card ≤ #{n ∈ smoothWindow x y | p ∣ n} := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine card_le_card_of_injOn (fun n ↦ p * n) (fun n hn ↦ ?_) fun a _ b _ hab ↦
    Nat.eq_of_mul_eq_mul_left hp.pos hab
  obtain ⟨a1, a2, a3, a4⟩ := (mem_smoothWindow (by positivity)).1 (mem_coe.1 hn)
  rw [mem_coe, mem_filter]
  refine ⟨(mem_smoothWindow hx).2 ⟨Nat.mul_pos hp.pos a1, ?_, ?_, fun q hq ↦ ?_⟩,
    dvd_mul_right _ _⟩
  · push_cast; rw [le_div_iff₀ hp0] at a2; linarith
  · push_cast
    rw [div_div, div_lt_iff₀ (by positivity)] at a3; linarith
  · rw [Nat.primeFactors_mul hp.ne_zero (by omega), mem_union, hp.primeFactors,
      mem_singleton] at hq
    rcases hq with rfl | hq
    exacts [hpy, a4 q hq]

/-- **Lower bound for smooth numbers.** Let `1 < z`, let `ρ ≤ 1` satisfy
`ρ K ≤ ∑_{z < p ≤ y} 1/p`, where `K ≥ log X / log z`, `K > 0`. Then the number of `y`-smooth
integers in `(x/4, x]` is at least `(x/4) ρ^j`, for `1 ≤ x ≤ X`, `x ≤ y z^j`. -/
theorem le_card_smoothWindow {y z X K ρ : ℝ} (hz : 1 < z) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hK : 0 < K) (hKX : Real.log X ≤ K * Real.log z)
    (hS : ρ * K ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊ with (z < ((p : ℕ) : ℝ)), 1 / (p : ℝ))
    (j : ℕ) {x : ℝ} (hx1 : 1 ≤ x) (hxX : x ≤ X) (hx : x ≤ y * z ^ j) :
    x / 4 * ρ ^ j ≤ (smoothWindow x y).card := by
  induction j generalizing x with
  | zero => simpa using div_four_le_card_smoothWindow hx1 (by simpa using hx)
  | succ j ih =>
    rcases le_or_gt x (y * z ^ j) with h | h
    · refine le_trans ?_ (ih hx1 hxX h)
      have := pow_le_pow_of_le_one hρ hρ1 (Nat.le_succ j)
      gcongr
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by
      by_contra hy
      have : y * z ^ (j + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hy) (by positivity)
      linarith
    have hyx : y < x := lt_of_le_of_lt (le_mul_of_one_le_right hy0.le (one_le_pow₀ hz.le)) h
    set T := (Nat.primesLE ⌊y⌋₊).filter (fun p : ℕ ↦ z < (p : ℝ)) with hT
    have hTm : ∀ p ∈ T, p.Prime ∧ (p : ℝ) ≤ y ∧ z < p := by
      intro p hp
      rw [hT, mem_filter, Nat.mem_primesLE] at hp
      exact ⟨hp.1.2, (Nat.le_floor_iff hy0.le).1 hp.1.1, hp.2⟩
    have h1 : ∀ p ∈ T, x / p / 4 * ρ ^ j ≤ (smoothWindow (x / p) y).card := by
      intro p hp
      obtain ⟨-, hpy, hzp⟩ := hTm p hp
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (1 : ℝ) ≤ p := by linarith
      refine ih ((one_le_div hp0).2 (by linarith)) ((div_le_self hx0.le hp1).trans hxX) ?_
      rw [div_le_iff₀ hp0]
      calc x ≤ y * z ^ (j + 1) := hx
        _ = y * z ^ j * z := by ring
        _ ≤ y * z ^ j * p := by gcongr
    have h2 : ∀ p ∈ T, (smoothWindow (x / p) y).card ≤
        (bipartiteAbove (fun p n : ℕ ↦ p ∣ n) (smoothWindow x y) p).card := fun p hp ↦
      card_smoothWindow_div_le hx0.le (hTm p hp).1 (hTm p hp).2.1
    have h3 : ∑ p ∈ T, ((bipartiteAbove (fun p n : ℕ ↦ p ∣ n) (smoothWindow x y) p).card : ℝ) ≤
        (smoothWindow x y).card * K := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := smoothWindow x y)
        (fun p n : ℕ ↦ p ∣ n)
      rw [← Nat.cast_sum, this, Nat.cast_sum, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
      obtain ⟨a1, a2, -, -⟩ := (mem_smoothWindow hx0.le).1 hn
      refine card_le_of_forall_lt_primeFactors hz hKX a1 (a2.trans hxX) _ fun p hp ↦ ?_
      rw [mem_bipartiteBelow] at hp
      exact ⟨(hTm p hp.1).2.2, Nat.mem_primeFactors.2 ⟨(hTm p hp.1).1, hp.2, by omega⟩⟩
    have h4 : x / 4 * ρ ^ (j + 1) * K ≤ (smoothWindow x y).card * K := by
      refine le_trans ?_ h3
      calc x / 4 * ρ ^ (j + 1) * K = x / 4 * ρ ^ j * (ρ * K) := by ring
        _ ≤ x / 4 * ρ ^ j * ∑ p ∈ T, 1 / (p : ℝ) := by gcongr
        _ = ∑ p ∈ T, x / p / 4 * ρ ^ j := by rw [mul_sum]; refine sum_congr rfl fun p _ ↦ by ring
        _ ≤ _ := sum_le_sum fun p hp ↦ (h1 p hp).trans (by exact_mod_cast h2 p hp)
    exact le_of_mul_le_mul_right h4 hK

/-- The completely multiplicative weight of Rankin's method: `t ^ Ω(n) / n` if all the prime factors
of `n` are larger than `w`, and `0` otherwise. -/
private def rankinWeight (w t : ℝ) : ℕ →* ℝ :=
  { toFun := fun n ↦ if ∀ p ∈ n.primeFactors, w < (p : ℝ) then t ^ Ω n / n else 0
    map_one' := by simp
    map_mul' := by
      intro m n
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [Nat.primeFactors_mul hm hn, ArithmeticFunction.cardFactors_mul hm hn]
      by_cases h1 : ∀ p ∈ m.primeFactors, w < (p : ℝ)
      · by_cases h2 : ∀ p ∈ n.primeFactors, w < (p : ℝ)
        · have h3 : ∀ p ∈ m.primeFactors ∪ n.primeFactors, w < (p : ℝ) := fun p hp ↦
            (mem_union.1 hp).elim (h1 p) (h2 p)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
          push_cast; rw [pow_add]; field_simp
        · rw [ite_eq_right h2, mul_zero,
            ite_eq_right fun h ↦ h2 fun p hp ↦ h p (mem_union_right _ hp)]
      · rw [ite_eq_right h1, zero_mul,
          ite_eq_right fun h ↦ h1 fun p hp ↦ h p (mem_union_left _ hp)] }

private lemma rankinWeight_apply (w t : ℝ) (n : ℕ) :
    rankinWeight w t n = if ∀ p ∈ n.primeFactors, w < (p : ℝ) then t ^ Ω n / n else 0 :=
  rfl

/-- Rankin's method: the weights of integers `≤ N` have sum at most the Euler product over the
primes `≤ N`, which is at most `exp (w ∑_{p ≤ N} 1/p)`. -/
private lemma sum_rankinWeight_le {w : ℝ} (hw : 0 < w) (N : ℕ) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    ∑ l ∈ A, rankinWeight w (w / 2) l ≤ Real.exp (w * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
  set t := w / 2 with ht
  have : 0 < t := by positivity
  have hprime : ∀ {p : ℕ}, p.Prime → rankinWeight w t p = if w < (p : ℝ) then t / p else 0 := by
    intro p hp
    rw [rankinWeight_apply, hp.primeFactors, ArithmeticFunction.cardFactors_apply_prime hp]
    simp
  have hu : ∀ {p : ℕ}, p.Prime →
      0 ≤ rankinWeight w t p ∧ rankinWeight w t p ≤ 1 / 2 ∧ rankinWeight w t p ≤ t / p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [hprime hp]
    split_ifs with h
    · refine ⟨by positivity, ?_, le_rfl⟩
      rw [div_le_iff₀ hp0]; linarith
    · exact ⟨le_rfl, by norm_num, by positivity⟩
  have hnn : ∀ n, 0 ≤ rankinWeight w t n := fun n ↦ by
    rw [rankinWeight_apply]; split_ifs <;> positivity
  have hE := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := rankinWeight w t) (fun {p} hp ↦ by
      obtain ⟨h1, h2, -⟩ := hu hp
      rw [Real.norm_of_nonneg h1]; linarith) (N + 1)).2
  have h1 : ∑ l ∈ A, rankinWeight w t l ≤
      ∏ p ∈ (N + 1).primesBelow, (1 - rankinWeight w t p)⁻¹ := by
    have hS : ∀ l ∈ A, l ∈ Nat.smoothNumbers (N + 1) := fun l hl ↦ by
      have h := mem_Icc.1 (hA hl)
      exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
    have h2 := sum_le_hasSum (A.subtype (· ∈ Nat.smoothNumbers (N + 1))) (fun i _ ↦ hnn i) hE
    refine le_trans (le_of_eq ?_) h2
    rw [sum_subtype_of_mem (f := fun l ↦ rankinWeight w t l) hS]
  have h2 : ∏ p ∈ (N + 1).primesBelow, (1 - rankinWeight w t p)⁻¹ ≤
      Real.exp (w * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
    rw [mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
    · have := (hu (Nat.prime_of_mem_primesBelow hp)).2.1
      exact inv_nonneg.2 (by linarith)
    · obtain ⟨h1, h2, h3⟩ := hu (Nat.prime_of_mem_primesBelow hp)
      set u := rankinWeight w t p
      have h4 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      have h5 : w * (1 / (p : ℝ)) = 2 * (t / p) := by rw [ht]; ring
      rw [h5]
      calc _ ≤ 1 + 2 * u := h4
        _ ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        _ ≤ _ := by gcongr
  exact h1.trans h2

/-- **Upper bound for integers without small prime factors.** The number of `l ≤ x` with exactly `m`
prime factors, all of them larger than `w > 0`, is at most `x (2/w)^m exp(w ∑_{p ≤ x} 1/p)`. -/
theorem card_rough_le {w : ℝ} (hw : 0 < w) (N m : ℕ) :
    ((#{l ∈ Icc 1 N | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < (p : ℝ)} : ℕ) : ℝ) ≤
      N * (2 / w) ^ m * Real.exp (w * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) := by
  set t := w / 2 with ht
  have : 0 < t := by positivity
  set A := {l ∈ Icc 1 N | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < (p : ℝ)} with hA
  have hAm : ∀ l ∈ A, 1 ≤ l ∧ l ≤ N ∧ Ω l = m ∧ ∀ p ∈ l.primeFactors, w < (p : ℝ) := by
    intro l hl; rw [hA, mem_filter, mem_Icc] at hl; tauto
  have h3 : ∀ l ∈ A, (1 : ℝ) ≤ N * (2 / w) ^ m * rankinWeight w t l := by
    intro l hl
    obtain ⟨a, b, c, d⟩ := hAm l hl
    have hl0 : (0 : ℝ) < l := by exact_mod_cast a
    have hlN : (l : ℝ) ≤ N := by exact_mod_cast b
    rw [rankinWeight_apply, ite_eq_left d, c]
    have : N * (2 / w) ^ m * (t ^ m / l) = N / l := by
      have e : (2 / w) ^ m * t ^ m = 1 := by rw [← mul_pow, ht]; field_simp; simp
      calc _ = N / l * ((2 / w) ^ m * t ^ m) := by ring
        _ = _ := by rw [e, mul_one]
    rw [this]; exact (one_le_div hl0).2 hlN
  calc (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ l ∈ A, N * (2 / w) ^ m * rankinWeight w t l := sum_le_sum h3
    _ = N * (2 / w) ^ m * ∑ l ∈ A, rankinWeight w t l := by rw [mul_sum]
    _ ≤ _ := by
        have := sum_rankinWeight_le hw N (A := A) (filter_subset _ _)
        gcongr

/-- The number of integers `k ≤ N` whose prime factors are at most `w` is at most
`(1 + log₂ N)^w`. -/
theorem card_smooth_le (N w : ℕ) :
    #{k ∈ Icc 1 N | ∀ p ∈ k.primeFactors, p ≤ w} ≤ (1 + Nat.log 2 N) ^ w := by
  have : #(Fintype.piFinset fun _ : Fin w ↦ range (1 + Nat.log 2 N)) = (1 + Nat.log 2 N) ^ w := by
    simp
  rw [← this]
  refine card_le_card_of_injOn (fun k i ↦ k.factorization (i + 1)) ?_ ?_
  · intro k hk
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ mem_range.2 ?_)
    change k.factorization (i + 1) < _
    rcases eq_or_ne (k.factorization (i + 1)) 0 with h0 | h0
    · rw [h0]; omega
    have hp : (i + 1 : ℕ).Prime := by
      by_contra h; exact h0 (Nat.factorization_eq_zero_of_not_prime _ h)
    have h1 := Nat.ordProj_le (i + 1 : ℕ) (n := k) (by omega)
    have h2 : 2 ^ k.factorization (i + 1) ≤ N :=
      (Nat.pow_le_pow_left hp.two_le _).trans (h1.trans hk.1.2)
    have := Nat.le_log_of_pow_le (by norm_num) h2
    omega
  · intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p ↦ ?_
    by_cases hp : 1 ≤ p ∧ p ≤ w
    · have := congrFun hab ⟨p - 1, by omega⟩
      simpa [Nat.sub_add_cancel hp.1] using this
    · have h (n : ℕ) (hn : ∀ p ∈ n.primeFactors, p ≤ w) : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact fun hm ↦ hp ⟨(Nat.prime_of_mem_primeFactors hm).one_le, hn p hm⟩
      rw [h a ha.2, h b hb.2]

end BohnenblustHille
