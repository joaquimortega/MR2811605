/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.BohrCorrespondence
public import BohnenblustHille.RandomSigns
public import BohnenblustHille.SmoothNumbers
public import BohnenblustHille.SidonUpper

/-!
# The Sidon constant of `{log n : n ≤ N}`: lower estimate, and Theorem 3

The lower estimate in Theorem 3 is due to R. de la Bretèche: random signs on the integers without
large prime factors. The polynomials constructed here have their coefficients in `(N/4, N]`; this is
used in the proof of Corollary 2. The signs are chosen on a finite net of the torus of the
variables `p^{-it}`, `p ≤ y`, made of roots of unity, and `y = ⌈exp (L/√2)⌉`, `L = logScale N`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `2 √(A (log 4 + y log (4N²))) + 1 ≤ 6 √(A y log N)` for `A, y ≥ 1` and `N ≥ 3`. -/
private theorem two_mul_sqrt_add_one_le {A y N : ℝ} (hA : 1 ≤ A) (hy : 1 ≤ y) (hN : 3 ≤ N) :
    2 * √(A * (Real.log 4 + y * Real.log (4 * N ^ 2))) + 1 ≤ 6 * √(A * y * Real.log N) := by
  have h2 := Real.log_two_lt_d9
  have h3 : (1.09 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
  have h4 := log_four_eq
  have hN' : 1.09 < Real.log N := h3.trans_le (Real.log_le_log (by norm_num) hN)
  have h7 : Real.log (4 * N ^ 2) = Real.log 4 + 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  set l := Real.log N
  have h8 : 1 ≤ A * y * l := by
    have : 1 ≤ A * y := one_le_mul_of_one_le_of_one_le hA hy
    nlinarith
  have h9 : A * (Real.log 4 + y * Real.log (4 * N ^ 2)) ≤ (5 / 2) ^ 2 * (A * y * l) := by
    have : Real.log 4 + y * Real.log (4 * N ^ 2) ≤ (5 / 2) ^ 2 * (y * l) := by
      rw [h7, h4]
      nlinarith [Real.log_pos one_lt_two]
    nlinarith
  have h10 := Real.sqrt_le_sqrt h9
  rw [Real.sqrt_mul (by positivity) (A * y * l), Real.sqrt_sq (by norm_num)] at h10
  have h11 : 1 ≤ √(A * y * l) := Real.one_le_sqrt.2 h8
  linarith

/-- The distance of two products of numbers of modulus `≤ 1` is at most the sum of the distances of
the factors. -/
private theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, prod_cons, sum_cons]
    have h1 := ih (fun i hi ↦ hf i (mem_cons_of_mem hi)) fun i hi ↦ hg i (mem_cons_of_mem hi)
    have h2 : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun i _ ↦ norm_nonneg (f i)) fun i hi ↦ hf i (mem_cons_of_mem hi)
    have h3 := hg a (mem_cons_self a s)
    calc _ = ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := by
          congr 1
          ring
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
          rw [← norm_mul, ← norm_mul]
          exact norm_add_le _ _
      _ ≤ _ := by
          gcongr
          · exact mul_le_of_le_one_right (norm_nonneg _) h2
          · exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h1

/-- For a `y`-smooth `n`, `n^{-it}` is the product of the powers of the `p^{-it}`, `p ≤ y`. -/
private theorem natCast_cpow_eq_prod {n y : ℕ} (hn : n ≠ 0) (hny : ∀ p ∈ n.primeFactors, p ≤ y)
    (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * Complex.I)) = ∏ p : Nat.primesLE y,
      Complex.exp (Real.log (p : ℕ) * -((t : ℂ) * Complex.I)) ^ n.factorization p := by
  have hsupp : n.factorization.support ⊆ Nat.primesLE y := by
    rw [Nat.support_factorization]
    exact fun p hp ↦ Nat.mem_primesLE.2 ⟨hny p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hlog : Real.log n = ∑ p : Nat.primesLE y, (n.factorization p : ℝ) * Real.log (p : ℕ) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _
      fun _ _ ↦ by rw [Nat.cast_zero, zero_mul], ← sum_coe_sort (Nat.primesLE y)]
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← Complex.natCast_log, hlog]
  push_cast
  rw [sum_mul, Complex.exp_sum]
  exact prod_congr rfl fun p _ ↦ by rw [← Complex.exp_natCast_mul, mul_assoc]

/-- `∑_{p ≤ y} v_p(n) ≤ n`. -/
private theorem sum_factorization_le {n : ℕ} (hn : n ≠ 0) (y : ℕ) :
    ∑ p : Nat.primesLE y, n.factorization p ≤ n := by
  have h : ∑ p : Nat.primesLE y, n.factorization p ≤ Ω n := by
    rw [sum_coe_sort (Nat.primesLE y) fun p ↦ n.factorization p,
      ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum]
    exact sum_le_sum_of_ne_zero fun p _ hp ↦ Finsupp.mem_support_iff.2 hp
  exact h.trans (Nat.lt_two_pow_self.le.trans (two_pow_cardFactors_le hn))

/-- For finitely many vectors `χ_w ∈ ℂ^A` with entries of modulus at most `1`, there are signs
`ε_a` with `|∑_a ε_a χ_w(a)| ≤ 2 √(#A log (4 #s))` for all `w ∈ s`. -/
private theorem exists_signs_norm_sum_le {A W : Type*} [Fintype A] {s : Finset W} (χ : W → A → ℂ)
    (hχ : ∀ w ∈ s, ∀ a, ‖χ w a‖ ≤ 1) :
    ∃ ε : A → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ w ∈ s, ‖∑ a, (ε a : ℂ) * χ w a‖ ≤
        2 * √(Fintype.card A * Real.log (4 * s.card)) := by
  -- random signs for the real and imaginary parts, with both signs
  set v : W × Fin 4 → A → ℝ := fun w a ↦
    ![(χ w.1 a).re, -(χ w.1 a).re, (χ w.1 a).im, -(χ w.1 a).im] w.2 with hv
  have hV : ∀ w ∈ s ×ˢ (univ : Finset (Fin 4)), ∑ a, v w a ^ 2 ≤ (Fintype.card A : ℝ) := by
    intro w hw
    refine (sum_le_card_nsmul univ _ 1 fun a _ ↦ ?_).trans_eq (by simp)
    have h := hχ w.1 (mem_product.1 hw).1 a
    have h1 := (Complex.abs_re_le_norm (χ w.1 a)).trans h
    have h2 := (Complex.abs_im_le_norm (χ w.1 a)).trans h
    obtain ⟨w, i⟩ := w
    fin_cases i <;> simp [hv, sq_le_one_iff_abs_le_one, h1, h2]
  obtain ⟨ε, hε, hsum⟩ := exists_signs_sum_le v hV
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  have h : ∀ i : Fin 4, ∑ a, ε a * v (w, i) a ≤
      √(2 * Fintype.card A * Real.log (4 * s.card)) := fun i ↦ by
    refine (hsum _ (mem_product.2 ⟨hw, mem_univ i⟩)).trans_eq ?_
    rw [card_product, card_univ, Fintype.card_fin, mul_comm s.card, Nat.cast_mul]
    norm_num
  have hlog : 0 ≤ Real.log (4 * s.card) := by exact_mod_cast Real.log_natCast_nonneg (4 * s.card)
  have hre : (∑ a, (ε a : ℂ) * χ w a).re = ∑ a, ε a * (χ w a).re := by
    simp [Complex.re_sum]
  have him : (∑ a, (ε a : ℂ) * χ w a).im = ∑ a, ε a * (χ w a).im := by
    simp [Complex.im_sum]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [hv, Matrix.cons_val, mul_neg, sum_neg_distrib] at h0 h1 h2 h3
  have hr := sq_le_sq' (neg_le.1 h1) h0
  have hi := sq_le_sq' (neg_le.1 h3) h2
  rw [← hre, Real.sq_sqrt (by positivity)] at hr
  rw [← him, Real.sq_sqrt (by positivity)] at hi
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

/-- A root of unity has modulus `1`. -/
private theorem norm_exp_two_pi_mul_I_div (G k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * k / G)‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * k / G =
    ((2 * Real.pi * k / G : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The `G`-th roots of unity are a net of the torus: every `t` has a choice `ω` of roots of unity
such that `n^{-it}` is within `n π / G` of `∏_{p ≤ y} ω_p^{v_p(n)}` for every `y`-smooth `n`. -/
private theorem exists_norm_natCast_cpow_sub_prod_le {G : ℕ} (hG : 0 < G) (y : ℕ) (t : ℝ) :
    ∃ ω : Nat.primesLE y → Fin G, ∀ n : ℕ, n ≠ 0 → (∀ p ∈ n.primeFactors, p ≤ y) →
      ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I)) - ∏ p : Nat.primesLE y,
        Complex.exp (2 * Real.pi * Complex.I * (ω p : ℕ) / G) ^ n.factorization p‖ ≤
        n * (Real.pi / G) := by
  set root : Fin G → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / G)
  have hroot1 : ∀ k, ‖root k‖ = 1 := fun k ↦ norm_exp_two_pi_mul_I_div G k
  set z : ℕ → ℂ := fun p ↦ Complex.exp (Real.log p * -((t : ℂ) * Complex.I)) with hz
  have hz1 : ∀ p, ‖z p‖ = 1 := fun p ↦ by
    rw [hz]
    dsimp only
    rw [show (Real.log p : ℂ) * -((t : ℂ) * Complex.I) =
      ((-(Real.log p * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  choose ω hω using fun p : Nat.primesLE y ↦ exists_norm_sub_exp_le hG (hz1 p)
  refine ⟨ω, fun n hn0 hny ↦ ?_⟩
  have hpow : ∀ p : Nat.primesLE y, ‖z p ^ n.factorization p - root (ω p) ^ n.factorization p‖ ≤
      n.factorization p * (Real.pi / G) := by
    intro p
    have h := norm_prod_sub_prod_le_sum (range (n.factorization p)) (fun _ ↦ z p)
      (fun _ ↦ root (ω p)) (fun _ _ ↦ (hz1 _).le) fun _ _ ↦ (hroot1 _).le
    simp only [prod_const, sum_const, card_range, nsmul_eq_mul] at h
    exact h.trans (by gcongr; exact hω p)
  rw [natCast_cpow_eq_prod hn0 hny]
  refine (norm_prod_sub_prod_le_sum univ _ _
    (fun p _ ↦ by rw [norm_pow, hz1, one_pow])
    fun p _ ↦ by rw [norm_pow, hroot1, one_pow]).trans ?_
  refine (sum_le_sum fun p _ ↦ hpow p).trans ?_
  rw [← sum_mul, ← Nat.cast_sum]
  gcongr
  exact sum_factorization_le hn0 y

/-- The logarithm of the number of vectors of the net, with the four vectors (real and imaginary
parts with both signs) for each of them. -/
private theorem log_four_mul_card_net_le {N y : ℕ} (hN : 1 ≤ N) :
    Real.log (4 * #(univ : Finset (Nat.primesLE y → Fin (4 * N ^ 2)))) ≤
      Real.log 4 + y * Real.log (4 * (N : ℝ) ^ 2) := by
  have hJy : #(Nat.primesLE y) ≤ y := by
    refine (card_le_card (t := Ioc 0 y) fun p hp ↦ ?_).trans_eq (by simp)
    obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.1 hp
    exact mem_Ioc.2 ⟨hpp.pos, hpy⟩
  have hlogG : 0 ≤ Real.log (4 * (N : ℝ) ^ 2) := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by nlinarith)
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  gcongr

/-- Random signs on a set `A` of `y`-smooth integers `≤ N`: the norm is at most
`6 √(#A y log N)`. -/
theorem exists_signs_dirichletSup_le {N y : ℕ} (hN : 3 ≤ N) (hy : 1 ≤ y) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hAy : ∀ n ∈ A, ∀ p ∈ n.primeFactors, p ≤ y) :
    ∃ a : ℕ → ℂ, (∀ n ∈ A, ‖a n‖ = 1) ∧ (∀ n ∉ A, a n = 0) ∧
      dirichletSup a N ≤ 6 * √(#A * y * Real.log N) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨0, by simp, by simp, by simp [dirichletSup, dirichletPoly]⟩
  set G := 4 * N ^ 2 with hG
  have hG0 : 0 < G := by positivity
  set χ : (Nat.primesLE y → Fin G) → ℕ → ℂ := fun ω n ↦ ∏ p : Nat.primesLE y,
    Complex.exp (2 * Real.pi * Complex.I * (ω p : ℕ) / G) ^ n.factorization p with hχ
  have hχ1 : ∀ ω n, ‖χ ω n‖ = 1 := fun ω n ↦ by
    rw [hχ]
    dsimp only
    rw [norm_prod]
    refine prod_eq_one fun p _ ↦ ?_
    rw [norm_pow, norm_exp_two_pi_mul_I_div, one_pow]
  obtain ⟨ε, hε, hsum⟩ := exists_signs_norm_sum_le (s := univ) (fun ω (n : A) ↦ χ ω n)
    fun ω _ n ↦ (hχ1 ω n).le
  set a : ℕ → ℂ := fun n ↦ if h : n ∈ A then (ε ⟨n, h⟩ : ℂ) else 0 with ha
  have ha1 : ∀ n ∈ A, ‖a n‖ = 1 := fun n hn ↦ by
    rcases hε ⟨n, hn⟩ with h | h <;> simp [ha, hn, h]
  have ha0 : ∀ n ∉ A, a n = 0 := fun n hn ↦ dite_eq_right hn
  refine ⟨a, ha1, ha0, ciSup_le fun t ↦ ?_⟩
  set X := (#A : ℝ) * (Real.log 4 + y * Real.log (4 * (N : ℝ) ^ 2)) with hX
  have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hAne.card_pos
  have hmain : ∀ ω, ‖∑ n : A, (ε n : ℂ) * χ ω n‖ ≤ 2 * √X := fun ω ↦ by
    refine (hsum ω (mem_univ _)).trans ?_
    rw [hX, Fintype.card_coe]
    gcongr
    exact log_four_mul_card_net_le (by omega)
  obtain ⟨ω, hω⟩ := exists_norm_natCast_cpow_sub_prod_le hG0 y t
  have hpoly : dirichletPoly a N (t * Complex.I) =
      ∑ n : A, (ε n : ℂ) * ((n : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
    rw [dirichletPoly, ← sum_subset hA fun n _ hn ↦ by rw [ha0 n hn, zero_mul], ← sum_coe_sort A]
    exact sum_congr rfl fun n _ ↦ by simp only [ha, dite_eq_left n.property, Subtype.coe_eta]
  have hdiff : ‖∑ n : A, (ε n : ℂ) * ((n : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) -
      ∑ n : A, (ε n : ℂ) * χ ω n‖ ≤ 1 := by
    have herr : ∀ n : A, ‖(ε n : ℂ) * ((n : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) -
        (ε n : ℂ) * χ ω n‖ ≤ N * (Real.pi / G) := by
      intro n
      have hn := mem_Icc.1 (hA n.property)
      have hεn : ‖(ε n : ℂ)‖ = 1 := by
        rcases hε n with h | h <;> simp [h]
      rw [← mul_sub, norm_mul, hεn, one_mul]
      refine (hω n (Nat.one_le_iff_ne_zero.1 hn.1) (hAy n n.property)).trans ?_
      gcongr
      exact hn.2
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ herr n).trans ?_)
    have hAN : #A ≤ N := (card_le_card hA).trans_eq (by simp)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hAN) (by positivity)).trans ?_
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show (N : ℝ) * (N * (Real.pi / G)) = Real.pi / 4 by
      rw [hG]
      push_cast
      field_simp]
    linarith [Real.pi_le_four]
  rw [hpoly]
  refine (norm_le_norm_add_norm_sub' _ (∑ n : A, (ε n : ℂ) * χ ω n)).trans ?_
  refine (add_le_add (hmain ω) hdiff).trans ?_
  exact two_mul_sqrt_add_one_le hA1 (by exact_mod_cast hy) (by exact_mod_cast hN)

/-- The least `j` with `N ≤ y z^j`, where `z = y^{1-δ}`, is at most `log N / log z`. -/
private theorem exists_le_mul_pow {y N δ : ℝ} (hy : 1 < y) (hN : 1 ≤ N)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ j : ℕ, N ≤ y * (y ^ (1 - δ)) ^ j ∧ (j : ℝ) ≤ Real.log N / ((1 - δ) * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < (1 - δ) * Real.log y := mul_pos (by linarith) hly
  have hz : 1 < y ^ (1 - δ) := Real.one_lt_rpow hy (by linarith)
  have hex : ∃ j : ℕ, N ≤ y * (y ^ (1 - δ)) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt N hz
    exact ⟨j, hj.le.trans (le_mul_of_one_le_left (by positivity) hy.le)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, (le_div_iff₀ hd).2 ?_⟩
  rcases h : Nat.find hex with _ | i
  · simpa using Real.log_nonneg hN
  have hi : y * (y ^ (1 - δ)) ^ i < N := not_le.1 (Nat.find_min hex (h ▸ i.lt_succ_self))
  have hlog := Real.log_lt_log (by positivity) hi
  rw [Real.log_mul hy0.ne' (by positivity), Real.log_pow, Real.log_rpow hy0] at hlog
  push_cast
  nlinarith [mul_pos hδ hly]

/-- The loss `j log (1/ρ)` in the count of smooth integers: if `0 ≤ j ≤ K`, `K = ℓ/((1-δ) t)` and
`ρ = δ/(2K)`, then `j log (2K/δ) ≤ (1 + 2δ) L/√2 + 2√2 c L/u`. Here `L² = ℓ u`, `u = log ℓ`,
`L/√2 ≤ t ≤ ℓ` and `c = log (2√2/(δ(1-δ)))`. -/
private theorem mul_log_div_le {ℓ u L t δ j : ℝ} (hL : L ^ 2 = ℓ * u) (hL0 : 0 < L)
    (hℓ : 0 < ℓ) (hu : u = Real.log ℓ) (hu1 : 1 ≤ u) (ht : L / √2 ≤ t)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hj0 : 0 ≤ j) (hj : j ≤ ℓ / ((1 - δ) * t)) :
    j * Real.log (2 * (ℓ / ((1 - δ) * t)) / δ) ≤
      (1 + 2 * δ) * (L / √2) + 2 * √2 * Real.log (2 * √2 / (δ * (1 - δ))) * (L / u) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h1δ : 0 < 1 - δ := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hu0 : 0 < u := by linarith
  set c := Real.log (2 * √2 / (δ * (1 - δ))) with hc
  have hc0 : 0 ≤ c := by
    refine Real.log_nonneg ((one_le_div (by positivity)).2 ?_)
    nlinarith
  set K := ℓ / ((1 - δ) * t) with hK
  have hK0 : 0 < K := by positivity
  have hKL : K ≤ √2 * L / ((1 - δ) * u) := by
    have h : ℓ / t ≤ √2 * L / u := by
      rw [div_le_div_iff₀ ht0 hu0, ← hL]
      rw [div_le_iff₀ hs0] at ht
      nlinarith [mul_le_mul_of_nonneg_left ht hL0.le]
    rw [hK, mul_comm (1 - δ) t, mul_comm (1 - δ) u, ← div_div, ← div_div]
    gcongr
  have hlog : Real.log (2 * K / δ) ≤ u / 2 + c := by
    have hle : 2 * K / δ ≤ 2 * √2 / (δ * (1 - δ)) * (L / u) := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKL zero_le_two) hδ.le).trans_eq ?_
      field_simp
    have hLu : Real.log (L / u) ≤ u / 2 := by
      have h : Real.log L = (u + Real.log u) / 2 := by
        have := congrArg Real.log hL
        rw [Real.log_pow, Real.log_mul hℓ.ne' hu0.ne', ← hu] at this
        push_cast at this
        linarith
      rw [Real.log_div hL0.ne' hu0.ne', h]
      linarith [Real.log_nonneg hu1]
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), ← hc]
    linarith
  have hjL : j ≤ √2 * L / ((1 - δ) * u) := hj.trans hKL
  have h1 : j * Real.log (2 * K / δ) ≤ √2 * L / ((1 - δ) * u) * (u / 2 + c) :=
    (mul_le_mul_of_nonneg_left hlog hj0).trans (mul_le_mul_of_nonneg_right hjL (by positivity))
  have h2 : 1 / (1 - δ) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ h1δ]
    nlinarith
  have h3 : √2 * L / ((1 - δ) * u) * (u / 2 + c) =
      1 / (1 - δ) * (L / √2) + 1 / (1 - δ) * (√2 * c * (L / u)) := by
    field_simp
    rw [hs]
  have h4 : 1 / (1 - δ) * (√2 * c * (L / u)) ≤ 2 * (√2 * c * (L / u)) := by
    gcongr
    linarith
  have h5 : 1 / (1 - δ) * (L / √2) ≤ (1 + 2 * δ) * (L / √2) := by gcongr
  linarith

/-- The logarithmic form of the lower bound `√N exp(-(1/√2 + ε) L) ≤ √#A / (6 √(y ℓ))`. -/
private theorem lower_exponent_le {ℓ u L t a ε δ c : ℝ} (hL0 : 0 < L) (hu : 0 < u)
    (hδ : δ ≤ ε / 4) (hc : 4 * √2 * c ≤ ε * u) (huL : 2 * u ≤ ε * L) (hL : 12 ≤ ε * L)
    (ht : t ≤ Real.log 2 + L / √2)
    (ha : ℓ - Real.log 4 - ((1 + 2 * δ) * (L / √2) + 2 * √2 * c * (L / u)) ≤ a) :
    ℓ / 2 + -(1 / √2 + ε) * L ≤ a / 2 - (Real.log 6 + (t + u) / 2) := by
  have h4 := log_four_eq
  have h2 := Real.log_two_lt_d9
  have h6 : Real.log 6 ≤ 1.8 := by
    have h3 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have := Real.log_three_lt_d9
    linarith
  have hε : 0 ≤ ε := (pos_of_mul_pos_left (by linarith : 0 < ε * L) hL0.le).le
  have h1 : δ * (L / √2) ≤ ε * L / 4 := by
    have : L / √2 ≤ L := div_le_self hL0.le (Real.one_le_sqrt.2 one_le_two)
    refine (mul_le_mul_of_nonneg_right hδ (by positivity)).trans ?_
    linarith [mul_le_mul_of_nonneg_left this hε]
  have h3 : √2 * c * (L / u) ≤ ε * L / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hu]
    linarith [mul_le_mul_of_nonneg_right hc hL0.le]
  have h5 : -(1 / √2 + ε) * L = -(L / √2) - ε * L := by ring
  linarith

/-- The facts on `ℓ = log N` that hold for `N` large in the lower estimate. -/
private theorem eventually_lower_facts {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop, T ≤ Real.log ℓ ∧ Real.log ℓ ≤ c * ℓ ∧ 2 ≤ ℓ := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop T,
    Real.isLittleO_log_id_atTop.bound hc, eventually_ge_atTop 2] with ℓ h1 h2 h3
  rw [id, Real.norm_of_nonneg (show 0 ≤ ℓ by linarith)] at h2
  exact ⟨h1, (Real.le_norm_self _).trans h2, h3⟩

/-- The facts on `ℓ = log N`, `u = log ℓ` and `L = √(ℓ u)` that hold for `N` large in the lower
estimate. -/
private theorem eventually_lower_scale {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log N ∧ 1 ≤ Real.log (Real.log N) ∧
      4 * √2 * c ≤ ε * Real.log (Real.log N) ∧ 12 ≤ ε * logScale N ∧
      2 * Real.log (Real.log N) ≤ ε * logScale N ∧ logScale N ≤ Real.log N / 2 := by
  set T := max 1 (max (4 * √2 * c / ε) (12 / ε))
  have hlim : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_lower_facts
    (c := min (1 / 4) (ε ^ 2 / 4)) (lt_min (by norm_num) (by positivity)) T)] with N hN
  obtain ⟨hT, hcℓ, hℓ2⟩ := hN
  set ℓ := Real.log N with hℓ
  set u := Real.log ℓ with hu
  set L := logScale N
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hT
  have hℓ0 : 0 < ℓ := by linarith
  have hL2 : L ^ 2 = ℓ * u := Real.sq_sqrt (mul_nonneg hℓ0.le (by linarith))
  have huℓ : u ≤ ℓ := Real.log_le_self hℓ0.le
  have huL : u ≤ L := Real.le_sqrt_of_sq_le (by rw [sq, ← hℓ, ← hu]; gcongr)
  have hL0 : 0 ≤ L := logScale_nonneg _
  have hcT : 4 * √2 * c ≤ ε * u := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    rwa [div_le_iff₀' hε] at this
  have h12u : 12 ≤ ε * u := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
    rwa [div_le_iff₀' hε] at this
  have h2uL : 2 * u ≤ ε * L := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left (hcℓ.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) hℓ0.le)) (show 0 ≤ u by linarith)
    rw [mul_pow ε L, hL2]
    linarith
  have hLℓ : L ≤ ℓ / 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left (hcℓ.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) hℓ0.le)) hℓ0.le
    rw [hL2]
    linarith
  exact ⟨hℓ2, hu1, hcT, h12u.trans (mul_le_mul_of_nonneg_left huL hε.le), h2uL, hLℓ⟩

/-- The bounds for `log y` when `y = ⌈exp (L/√2)⌉`. -/
private theorem log_ceil_exp_div_sqrt_two {L : ℝ} (hL : 0 < L) :
    1 < (⌈Real.exp (L / √2)⌉₊ : ℝ) ∧ L / √2 ≤ Real.log ⌈Real.exp (L / √2)⌉₊ ∧
      Real.log ⌈Real.exp (L / √2)⌉₊ ≤ Real.log 2 + L / √2 := by
  have hexp : 1 < Real.exp (L / √2) := Real.one_lt_exp_iff.2 (by positivity)
  set Y := ⌈Real.exp (L / √2)⌉₊
  have hYexp : Real.exp (L / √2) ≤ Y := Nat.le_ceil _
  have hY1 : (1 : ℝ) < Y := hexp.trans_le hYexp
  have hY0 : (0 : ℝ) < Y := by linarith
  refine ⟨hY1, (Real.le_log_iff_exp_le hY0).2 hYexp, ?_⟩
  have h : (Y : ℝ) ≤ 2 * Real.exp (L / √2) := by
    have : (Y : ℝ) < Real.exp (L / √2) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
    linarith
  refine (Real.log_le_log hY0 h).trans_eq ?_
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]

/-- The logarithm of the number of `y`-smooth integers in `(N/4, N]`, when
`δ/2 ≤ ∑_{y^{1-δ} < p ≤ y} 1/p` and `L/√2 ≤ log y ≤ ℓ`. -/
private theorem le_log_card_smoothWindow {N Y : ℕ} {δ u L : ℝ} (hN : 1 ≤ N) (hY : 1 < (Y : ℝ))
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hsum : δ / 2 ≤ ∑ p ∈ Nat.primesLE ⌊(Y : ℝ)⌋₊ with ((Y : ℝ) ^ (1 - δ) < ((p : ℕ) : ℝ)),
      1 / (p : ℝ))
    (hℓ : 0 < Real.log N) (hu : u = Real.log (Real.log N)) (hu1 : 1 ≤ u)
    (hL : L ^ 2 = Real.log N * u) (hL0 : 0 < L) (htlow : L / √2 ≤ Real.log Y)
    (htℓ : Real.log Y ≤ Real.log N) :
    (0 : ℝ) < #(smoothWindow N Y) ∧
      Real.log N - Real.log 4 - ((1 + 2 * δ) * (L / √2) +
        2 * √2 * Real.log (2 * √2 / (δ * (1 - δ))) * (L / u)) ≤
        Real.log #(smoothWindow N Y) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  obtain ⟨j, hj, hjle⟩ := exists_le_mul_pow hY hN1 hδ (show δ < 1 by linarith)
  have ht0 : 0 < Real.log Y := Real.log_pos hY
  have h1δ : 0 < 1 - δ := by linarith
  set K := Real.log N / ((1 - δ) * Real.log Y) with hK
  have hK0 : 0 < K := by positivity
  have hK1 : 1 ≤ K := by
    refine (one_le_div (by positivity)).2 (le_trans ?_ htℓ)
    exact mul_le_of_le_one_left ht0.le (by linarith)
  set ρ := δ / (2 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hcard : (N : ℝ) / 4 * ρ ^ j ≤ (smoothWindow N Y).card := by
    refine le_card_smoothWindow (z := (Y : ℝ) ^ (1 - δ)) (X := N) (K := K)
      (Real.one_lt_rpow hY h1δ) hρ0.le hρ1 hK0 ?_ ?_ j hN1 le_rfl hj
    · refine le_of_eq ?_
      rw [Real.log_rpow hY0, hK, div_mul_cancel₀ _ (by positivity)]
    · have h : ρ * K = δ / 2 := by
        rw [hρ]
        field_simp
      exact h.le.trans hsum
  refine ⟨lt_of_lt_of_le (by positivity) hcard, ?_⟩
  have h := Real.log_le_log (by positivity) hcard
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div hN0.ne' four_ne_zero,
    Real.log_pow] at h
  have hρlog : Real.log ρ = -Real.log (2 * K / δ) := by
    rw [← Real.log_inv, inv_div]
  have := mul_log_div_le (j := j) hL hL0 hℓ hu hu1 htlow hδ hδ2 (Nat.cast_nonneg _) hjle
  rw [hρlog] at h
  linarith

/-- Dividing a Dirichlet polynomial with unimodular coefficients on `A` by a bound `M` of its
norm. -/
private theorem exists_dirichletSup_le_one_of_unimodular {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {a : ℕ → ℂ} (ha1 : ∀ n ∈ A, ‖a n‖ = 1) (ha0 : ∀ n ∉ A, a n = 0) {M : ℝ} (hM : 0 < M)
    (hsup : dirichletSup a N ≤ M) :
    ∃ b : ℕ → ℂ, (∀ n, b n ≠ 0 → n ∈ A) ∧ dirichletSup b N ≤ 1 ∧
      ∑ n ∈ Icc 1 N, ‖b n‖ = #A / M := by
  have hnorm : ∀ n, ‖(M : ℂ)⁻¹ * a n‖ = M⁻¹ * ‖a n‖ := fun n ↦ by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hM.le]
  refine ⟨fun n ↦ (M : ℂ)⁻¹ * a n, fun n hn ↦ ?_, ciSup_le fun t ↦ ?_, ?_⟩
  · by_contra h
    exact hn (by simp only [ha0 n h, mul_zero])
  · have h : dirichletPoly (fun n ↦ (M : ℂ)⁻¹ * a n) N (t * Complex.I) =
        (M : ℂ)⁻¹ * dirichletPoly a N (t * Complex.I) := by
      rw [dirichletPoly, dirichletPoly, mul_sum]
      exact sum_congr rfl fun n _ ↦ mul_assoc _ _ _
    rw [h, norm_mul, norm_inv, Complex.norm_of_nonneg hM.le, inv_mul_le_one₀ hM]
    exact (norm_dirichletPoly_le_dirichletSup a N t).trans hsup
  · rw [← sum_subset hA fun n _ hn ↦ by simp only [ha0 n hn, mul_zero, norm_zero],
      sum_congr rfl fun n hn ↦ by rw [hnorm, ha1 n hn, mul_one], sum_const, nsmul_eq_mul,
      div_eq_mul_inv]

/-- The quotient `#A / (6 √(#A y ℓ))` of the normalised polynomial is at least
`√N exp(-(1/√2 + ε) L)`, given the lower bound for `log #A`. -/
private theorem sqrt_mul_exp_le_card_div {N Y : ℕ} {a u L ε δ c : ℝ} (hN : 0 < N)
    (hY : 0 < (Y : ℝ)) (ha : 0 < a) (hℓ : 0 < Real.log N) (hu : u = Real.log (Real.log N))
    (hu0 : 0 < u) (hL0 : 0 < L) (hδ : δ ≤ ε / 4) (hc : 4 * √2 * c ≤ ε * u) (huL : 2 * u ≤ ε * L)
    (hL : 12 ≤ ε * L) (ht : Real.log Y ≤ Real.log 2 + L / √2)
    (hlog : Real.log N - Real.log 4 - ((1 + 2 * δ) * (L / √2) + 2 * √2 * c * (L / u)) ≤
      Real.log a) :
    √N * Real.exp (-(1 / √2 + ε) * L) ≤ a / (6 * √(a * Y * Real.log N)) := by
  have hsqrtN : √(N : ℝ) = Real.exp (Real.log N / 2) :=
    sqrt_eq_exp_log_div_two (Nat.cast_pos.2 hN)
  have hquot : a / (6 * √(a * Y * Real.log N)) =
      Real.exp (Real.log a / 2 - (Real.log 6 + (Real.log Y + u) / 2)) := by
    have h1 : √a = Real.exp (Real.log a / 2) := by
      rw [Real.exp_half, Real.exp_log ha]
    have h2 : √((Y : ℝ) * Real.log N) = Real.exp ((Real.log Y + u) / 2) := by
      rw [Real.exp_half, Real.exp_add, Real.exp_log hY, hu, Real.exp_log hℓ]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6), ← h1, ← h2,
      mul_assoc a, Real.sqrt_mul ha.le, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -6 * √((Y : ℝ) * Real.log N) * Real.mul_self_sqrt ha.le
  rw [hsqrtN, hquot, ← Real.exp_add, Real.exp_le_exp]
  exact lower_exponent_le hL0 hu0 hδ hc huL hL ht hlog

/-- **The polynomials of R. de la Bretèche.** For every `ε > 0` and `N` large there is a Dirichlet
polynomial `Q` with coefficients in `(N/4, N]`, `‖Q‖_∞ ≤ 1` and
`∑ |a_n| ≥ √N exp(-(1/√2 + ε) √(log N log log N))`. -/
theorem eventually_exists_dirichletSup_le_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ → ℂ, (∀ n, a n ≠ 0 → N < 4 * n ∧ n ≤ N) ∧
      dirichletSup a N ≤ 1 ∧
      √N * Real.exp (-(1 / √2 + ε) * logScale N) ≤ ∑ n ∈ Icc 1 N, ‖a n‖ := by
  -- `δ` is the width `y^{1-δ} < p ≤ y` of the primes used to count the smooth integers
  set δ := min (1 / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  -- the primes are at most `y = ⌈exp (L/√2)⌉`, which tends to infinity
  have hy : Tendsto (fun N : ℕ ↦ (⌈Real.exp (logScale N / √2)⌉₊ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_ceil _) (Real.tendsto_exp_atTop.comp
      ((tendsto_logScale_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)))
  filter_upwards [eventually_lower_scale hε (Real.log (2 * √2 / (δ * (1 - δ)))),
    eventually_ge_atTop 3, hy.eventually (eventually_le_sum_primes_one_div hδ (by linarith))]
    with N hN hN3 hsum
  obtain ⟨hℓ2, hu1, hcT, h12L, h2uL, hLℓ⟩ := hN
  set ℓ := Real.log N
  set u := Real.log ℓ with hu
  set L := logScale N
  have hℓ0 : 0 < ℓ := by linarith
  have hL2 : L ^ 2 = ℓ * u := Real.sq_sqrt (mul_nonneg hℓ0.le (by linarith))
  have hL0 : 0 < L := pos_of_mul_pos_right (by linarith : 0 < ε * L) hε.le
  set Y := ⌈Real.exp (L / √2)⌉₊
  obtain ⟨hY1, htlow, htup⟩ : 1 < (Y : ℝ) ∧ L / √2 ≤ Real.log Y ∧
      Real.log Y ≤ Real.log 2 + L / √2 := log_ceil_exp_div_sqrt_two hL0
  have htℓ : Real.log Y ≤ ℓ := by
    have h1 : L / √2 ≤ L := div_le_self hL0.le (Real.one_le_sqrt.2 one_le_two)
    have := Real.log_two_lt_d9
    linarith
  -- the number of `y`-smooth integers
  obtain ⟨hA0, hlogA⟩ := le_log_card_smoothWindow (N := N) (Y := Y) (by omega) hY1 hδ hδ2 hsum
    hℓ0 hu hu1 hL2 hL0 htlow htℓ
  set A := smoothWindow (N : ℝ) (Y : ℝ)
  have hmem : ∀ n ∈ A, n ∈ Icc 1 N ∧ N < 4 * n ∧ ∀ p ∈ n.primeFactors, p ≤ Y := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hn
    refine ⟨by rwa [Nat.floor_natCast] at h1, ?_, fun p hp ↦ by exact_mod_cast h3 p hp⟩
    rw [div_lt_iff₀' four_pos] at h2
    exact_mod_cast h2
  -- random signs on `A`, normalized
  obtain ⟨a, ha1, ha0, hsup⟩ := exists_signs_dirichletSup_le hN3
    (show 1 ≤ Y by exact_mod_cast hY1.le) (fun n hn ↦ (hmem n hn).1) fun n hn ↦ (hmem n hn).2.2
  have hY0 : (0 : ℝ) < Y := by linarith
  obtain ⟨b, hb, hb1, hbsum⟩ := exists_dirichletSup_le_one_of_unimodular
    (fun n hn ↦ (hmem n hn).1) ha1 ha0 (M := 6 * √(#A * Y * ℓ)) (by positivity) hsup
  refine ⟨b, fun n hn ↦ ⟨(hmem n (hb n hn)).2.1, (mem_Icc.1 (hmem n (hb n hn)).1).2⟩, hb1, ?_⟩
  rw [hbsum]
  exact sqrt_mul_exp_le_card_div (by omega) hY0 hA0 hℓ0 hu (by linarith) hL0 (min_le_right _ _)
    hcT h2uL h12L htup hlogA

/-- **Theorem 3, lower estimate**: for every `ε > 0`,
`S(N) ≥ √N exp((-1/√2 - ε) √(log N log log N))` for `N` large. -/
theorem eventually_le_dirichletSidon {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      √N * Real.exp ((-(1 / √2) - ε) * logScale N) ≤ dirichletSidon N := by
  filter_upwards [eventually_exists_dirichletSup_le_one hε] with N hN
  obtain ⟨a, -, h1, h2⟩ := hN
  have h3 := sum_norm_le_dirichletSidon_mul a N
  have h4 : 0 ≤ dirichletSidon N := (isLeast_dirichletSidon N).1.1
  rw [show -(1 / √2) - ε = -(1 / √2 + ε) by ring]
  exact h2.trans (h3.trans (mul_le_of_le_one_right h4 h1))

/-- **Theorem 3**: `S(N) = √N exp((-1/√2 + o(1)) √(log N log log N))` when `N → ∞`. -/
theorem theorem3 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      dirichletSidon N =
        √N * Real.exp ((-(1 / √2) + ε N) * √(Real.log N * Real.log (Real.log N))) := by
  have hL : ∀ᶠ N : ℕ in atTop, 0 < logScale N :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Real.exp 1))).mono
      fun N hN ↦ logScale_pos hN
  have hN0 : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < √N :=
    (eventually_gt_atTop 0).mono fun N hN ↦ Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  refine ⟨fun N ↦ Real.log (dirichletSidon N / √N) / logScale N + 1 / √2, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hL, hN0, eventually_dirichletSidon_le (half_pos he),
      eventually_le_dirichletSidon (half_pos he)] with N h1 h2 h3 h4
    have h5 : 0 < dirichletSidon N := lt_of_lt_of_le (by positivity) h4
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h6 : Real.log (dirichletSidon N / √N) ≤ (-(1 / √2) + e / 2) * logScale N := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ h2]; linarith
    have h7 : (-(1 / √2) - e / 2) * logScale N ≤ Real.log (dirichletSidon N / √N) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h2]; linarith
    rw [← div_le_iff₀ h1] at h6
    rw [← le_div_iff₀ h1] at h7
    constructor <;> linarith
  · filter_upwards [hL, hN0, eventually_le_dirichletSidon one_pos] with N h1 h2 h4
    have h5 : 0 < dirichletSidon N := lt_of_lt_of_le (by positivity) h4
    change _ = √N * Real.exp (_ * logScale N)
    have : (-(1 / √2) + (Real.log (dirichletSidon N / √N) / logScale N + 1 / √2)) * logScale N
        = Real.log (dirichletSidon N / √N) := by
      field_simp
      ring
    rw [this, Real.exp_log (by positivity)]
    field_simp

end BohnenblustHille
