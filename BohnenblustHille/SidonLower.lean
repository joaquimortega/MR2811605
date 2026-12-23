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
used in the proof of Corollary 2.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-- `2 √(A (log 4 + y log (4N²))) + 1 ≤ 6 √(A y log N)` for `A, y ≥ 1` and `N ≥ 3`. -/
private theorem two_mul_sqrt_add_one_le {A y N : ℝ} (hA : 1 ≤ A) (hy : 1 ≤ y) (hN : 3 ≤ N) :
    2 * √(A * (Real.log 4 + y * Real.log (4 * N ^ 2))) + 1 ≤ 6 * √(A * y * Real.log N) := by
  have h2 := Real.log_two_lt_d9
  have h3 : (1.09 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h : Real.exp 1.09 = Real.exp 1 * Real.exp 0.09 := by
      rw [← Real.exp_add]
      norm_num
    have h5 : Real.exp 0.09 ≤ 1 / (1 - 0.09) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h6 := Real.exp_one_lt_d9
    rw [h]
    nlinarith [Real.exp_pos 0.09]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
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
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have h1 := ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) fun i hi ↦ hg i (mem_insert_of_mem hi)
    have h2 : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun i _ ↦ norm_nonneg (f i)) fun i hi ↦ hf i (mem_insert_of_mem hi)
    have h3 := hg a (mem_insert_self a s)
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

/-- Random signs on a set `A` of `y`-smooth integers `≤ N`: the norm is at most
`6 √(#A y log N)`. -/
theorem exists_signs_dirichletSup_le {N y : ℕ} (hN : 3 ≤ N) (hy : 1 ≤ y) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hAy : ∀ n ∈ A, ∀ p ∈ n.primeFactors, p ≤ y) :
    ∃ a : ℕ → ℂ, (∀ n ∈ A, ‖a n‖ = 1) ∧ (∀ n ∉ A, a n = 0) ∧
      dirichletSup a N ≤ 6 * √(#A * y * Real.log N) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨0, by simp, by simp, by simp [dirichletSup, dirichletPoly]⟩
  set J := Nat.primesLE y
  set G := 4 * N ^ 2 with hG
  have hG0 : 0 < G := by positivity
  set root : Fin G → ℂ := fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / G) with hroot
  have hroot1 : ∀ k, ‖root k‖ = 1 := fun k ↦ by
    rw [hroot]
    dsimp only
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℕ) / G =
      ((2 * Real.pi * (k : ℕ) / G : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set χ : (J → Fin G) → ℕ → ℂ := fun ω n ↦ ∏ p : J, root (ω p) ^ n.factorization p with hχ
  have hχ1 : ∀ ω n, ‖χ ω n‖ = 1 := fun ω n ↦ by
    rw [hχ]
    simp only [norm_prod, norm_pow, hroot1, one_pow, prod_const_one]
  -- random signs for the real and imaginary parts, with both signs
  set v : (J → Fin G) × Fin 4 → A → ℝ := fun w n ↦
    ![(χ w.1 n).re, -(χ w.1 n).re, (χ w.1 n).im, -(χ w.1 n).im] w.2 with hv
  have hV : ∀ w ∈ (univ : Finset ((J → Fin G) × Fin 4)), ∑ n, v w n ^ 2 ≤ (#A : ℝ) := by
    intro w _
    refine (sum_le_card_nsmul univ _ 1 fun n _ ↦ ?_).trans_eq (by simp)
    have h1 := Complex.abs_re_le_norm (χ w.1 n)
    have h2 := Complex.abs_im_le_norm (χ w.1 n)
    rw [hχ1] at h1 h2
    obtain ⟨ω, i⟩ := w
    fin_cases i <;> simp [hv, sq_le_one_iff_abs_le_one, h1, h2]
  obtain ⟨ε, hε, hsum⟩ := exists_signs_sum_le v hV
  set a : ℕ → ℂ := fun n ↦ if h : n ∈ A then (ε ⟨n, h⟩ : ℂ) else 0 with ha
  have ha1 : ∀ n ∈ A, ‖a n‖ = 1 := fun n hn ↦ by
    rcases hε ⟨n, hn⟩ with h | h <;> simp [ha, hn, h]
  have ha0 : ∀ n ∉ A, a n = 0 := fun n hn ↦ dite_eq_right hn
  refine ⟨a, ha1, ha0, ?_⟩
  set X := (#A : ℝ) * (Real.log 4 + y * Real.log (4 * (N : ℝ) ^ 2)) with hX
  have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hAne.card_pos
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogG : 0 ≤ Real.log (4 * (N : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  set M := √(2 * (#A : ℝ) * Real.log #(univ : Finset ((J → Fin G) × Fin 4))) with hM
  have hM2 : M ^ 2 ≤ 2 * X := by
    have hcard : #(univ : Finset ((J → Fin G) × Fin 4)) = G ^ #J * 4 := by
      simp
    have hJy : #J ≤ y := by
      refine (card_le_card (t := Ioc 0 y) fun p hp ↦ ?_).trans_eq (by simp)
      obtain ⟨hpy, hpp⟩ := Nat.mem_primesLE.1 hp
      exact mem_Ioc.2 ⟨hpp.pos, hpy⟩
    have hlog : Real.log #(univ : Finset ((J → Fin G) × Fin 4)) ≤
        Real.log 4 + y * Real.log (4 * (N : ℝ) ^ 2) := by
      rw [hcard, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by norm_num),
        Real.log_pow, add_comm, hG]
      push_cast
      gcongr
    rw [hM, Real.sq_sqrt (by positivity), hX, mul_assoc]
    gcongr
  have hmain : ∀ ω, ‖∑ n : A, (ε n : ℂ) * χ ω n‖ ≤ 2 * √X := by
    intro ω
    have h : ∀ i : Fin 4, ∑ n, ε n * v (ω, i) n ≤ M := fun i ↦ hsum _ (mem_univ _)
    have hre : (∑ n : A, (ε n : ℂ) * χ ω n).re = ∑ n, ε n * (χ ω n).re := by
      simp [Complex.re_sum]
    have him : (∑ n : A, (ε n : ℂ) * χ ω n).im = ∑ n, ε n * (χ ω n).im := by
      simp [Complex.im_sum]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [hv, Matrix.cons_val, mul_neg, sum_neg_distrib] at h0 h1 h2 h3
    have hr := sq_le_sq' (neg_le.1 h1) h0
    have hi := sq_le_sq' (neg_le.1 h3) h2
    rw [← hre] at hr
    rw [← him] at hi
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  refine ciSup_le fun t ↦ ?_
  -- the net of roots of unity
  set z : ℕ → ℂ := fun p ↦ Complex.exp (Real.log p * -((t : ℂ) * Complex.I)) with hz
  have hz1 : ∀ p, ‖z p‖ = 1 := fun p ↦ by
    rw [hz]
    dsimp only
    rw [show (Real.log p : ℂ) * -((t : ℂ) * Complex.I) =
      ((-(Real.log p * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  choose ω hω using fun p : J ↦ exists_norm_sub_exp_le hG0 (hz1 p)
  have hpoly : dirichletPoly a N (t * Complex.I) =
      ∑ n : A, (ε n : ℂ) * ∏ p : J, z p ^ (n : ℕ).factorization p := by
    rw [dirichletPoly, ← sum_subset hA fun n _ hn ↦ by rw [ha0 n hn, zero_mul], ← sum_coe_sort A]
    refine sum_congr rfl fun n _ ↦ ?_
    have hn0 := Nat.one_le_iff_ne_zero.1 (mem_Icc.1 (hA n.property)).1
    rw [natCast_cpow_eq_prod hn0 (hAy n n.property)]
    simp only [ha, dite_eq_left n.property, Subtype.coe_eta, hz]
    rfl
  have herr : ∀ n : A, ‖(ε n : ℂ) * ∏ p : J, z p ^ (n : ℕ).factorization p -
      (ε n : ℂ) * χ ω n‖ ≤ N * (Real.pi / G) := by
    intro n
    have hn := mem_Icc.1 (hA n.property)
    have hn0 : (n : ℕ) ≠ 0 := Nat.one_le_iff_ne_zero.1 hn.1
    have hεn : ‖(ε n : ℂ)‖ = 1 := by
      rcases hε n with h | h <;> simp [h]
    rw [← mul_sub, norm_mul, hεn, one_mul]
    have hpow : ∀ p : J, ‖z p ^ (n : ℕ).factorization p - root (ω p) ^ (n : ℕ).factorization p‖ ≤
        (n : ℕ).factorization p * (Real.pi / G) := by
      intro p
      have h := norm_prod_sub_prod_le_sum (range ((n : ℕ).factorization p)) (fun _ ↦ z p)
        (fun _ ↦ root (ω p)) (fun _ _ ↦ (hz1 _).le) fun _ _ ↦ (hroot1 _).le
      simp only [prod_const, sum_const, card_range, nsmul_eq_mul] at h
      exact h.trans (by gcongr; exact hω p)
    refine (norm_prod_sub_prod_le_sum univ _ _
      (fun p _ ↦ by rw [norm_pow, hz1, one_pow])
      fun p _ ↦ by rw [norm_pow, hroot1, one_pow]).trans ?_
    refine (sum_le_sum fun p _ ↦ hpow p).trans ?_
    rw [← sum_mul, ← Nat.cast_sum]
    gcongr
    exact (sum_factorization_le hn0 y).trans hn.2
  have hdiff : ‖∑ n : A, (ε n : ℂ) * ∏ p : J, z p ^ (n : ℕ).factorization p -
      ∑ n : A, (ε n : ℂ) * χ ω n‖ ≤ 1 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ ↦ herr n).trans ?_)
    have hAN : #A ≤ N := (card_le_card hA).trans_eq (by simp)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hAN) (by positivity)).trans ?_
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [show (N : ℝ) * (N * (Real.pi / G)) = Real.pi / 4 by
      rw [hG]
      push_cast
      field_simp]
    linarith [Real.pi_le_four]
  rw [hpoly]
  refine (norm_le_norm_add_norm_sub' _ (∑ n : A, (ε n : ℂ) * χ ω n)).trans ?_
  refine (add_le_add (hmain ω) hdiff).trans ?_
  exact two_mul_sqrt_add_one_le hA1 (by exact_mod_cast hy) hN'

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
  classical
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
    (hℓ : 0 < ℓ) (hu : u = Real.log ℓ) (hu1 : 1 ≤ u) (ht : L / √2 ≤ t) (htℓ : t ≤ ℓ)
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
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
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

/-- **The polynomials of R. de la Bretèche.** For every `ε > 0` and `N` large there is a Dirichlet
polynomial `Q` with coefficients in `(N/4, N]`, `‖Q‖_∞ ≤ 1` and
`∑ |a_n| ≥ √N exp(-(1/√2 + ε) √(log N log log N))`. -/
theorem eventually_exists_dirichletSup_le_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ → ℂ, (∀ n, a n ≠ 0 → N < 4 * n ∧ n ≤ N) ∧
      dirichletSup a N ≤ 1 ∧
      √N * Real.exp (-(1 / √2 + ε) * logScale N) ≤ ∑ n ∈ Icc 1 N, ‖a n‖ := by
  classical
  -- `δ` is the width `y^{1-δ} < p ≤ y` of the primes used to count the smooth integers
  set δ := min (1 / 2) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  set c := Real.log (2 * √2 / (δ * (1 - δ)))
  set T := max 1 (max (4 * √2 * c / ε) (12 / ε))
  set y : ℕ → ℕ := fun N ↦ ⌈Real.exp (logScale N / √2)⌉₊
  have hlim : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfacts := hlim.eventually (eventually_lower_facts
    (c := min (1 / 4) (ε ^ 2 / 4)) (lt_min (by norm_num) (by positivity)) T)
  -- `u ≤ L`, so that `L` and `y` tend to infinity
  have huL : ∀ᶠ N : ℕ in atTop, Real.log (Real.log N) ≤ logScale N := by
    filter_upwards [hfacts] with N hN
    obtain ⟨hT, -, hℓ⟩ := hN
    have h1 : 1 ≤ Real.log (Real.log N) := (le_max_left _ _).trans hT
    have h2 : Real.log (Real.log N) ≤ Real.log N := Real.log_le_self (by linarith)
    exact Real.le_sqrt_of_sq_le (by rw [sq]; gcongr)
  have hy : Tendsto (fun N ↦ (y N : ℝ)) atTop atTop := by
    have h : Tendsto (fun N : ℕ ↦ Real.log (Real.log N) / √2) atTop atTop :=
      (Real.tendsto_log_atTop.comp hlim).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ h
    filter_upwards [huL] with N hN
    refine le_trans ?_ (Nat.le_ceil _)
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : Real.log (Real.log N) / √2 ≤ logScale N / √2 := by gcongr
    linarith
  filter_upwards [hfacts, huL, eventually_ge_atTop 3,
    hy.eventually (eventually_le_sum_primes_one_div hδ (by linarith))] with N hN huL hN3 hsum
  obtain ⟨hT, hcℓ, hℓ2⟩ := hN
  set ℓ := Real.log N with hℓ
  set u := Real.log ℓ with hu
  set L := logScale N
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hT
  have hcT : 4 * √2 * c ≤ ε * u := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
    rwa [div_le_iff₀' hε] at this
  have h12u : 12 ≤ ε * u := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
    rwa [div_le_iff₀' hε] at this
  have hℓ0 : 0 < ℓ := by linarith
  have hL2 : L ^ 2 = ℓ * u := Real.sq_sqrt (mul_nonneg hℓ0.le (by linarith))
  have hL0 : 0 < L := by linarith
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
  -- the primes are at most `y = ⌈exp (L/√2)⌉`
  set Y := y N
  have hexp : 1 < Real.exp (L / √2) := Real.one_lt_exp_iff.2 (by positivity)
  have hYexp : Real.exp (L / √2) ≤ Y := Nat.le_ceil _
  have hY1 : (1 : ℝ) < Y := hexp.trans_le hYexp
  have hY0 : (0 : ℝ) < Y := by linarith
  have htlow : L / √2 ≤ Real.log Y := (Real.le_log_iff_exp_le hY0).2 hYexp
  have htup : Real.log Y ≤ Real.log 2 + L / √2 := by
    have h : (Y : ℝ) ≤ 2 * Real.exp (L / √2) := by
      have : (Y : ℝ) < Real.exp (L / √2) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
      linarith
    refine (Real.log_le_log hY0 h).trans_eq ?_
    rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp]
  have htℓ : Real.log Y ≤ ℓ := by
    have h1 : L / √2 ≤ L := div_le_self hL0.le (Real.one_le_sqrt.2 one_le_two)
    have := Real.log_two_lt_d9
    linarith
  -- the number of `y`-smooth integers
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast show 1 ≤ N by omega
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨j, hj, hjle⟩ := exists_le_mul_pow hY1 hN1 hδ (show δ < 1 by linarith)
  have ht0 : 0 < Real.log Y := Real.log_pos hY1
  have h1δ : 0 < 1 - δ := by linarith
  set K := ℓ / ((1 - δ) * Real.log Y) with hK
  have hK0 : 0 < K := by positivity
  have hK1 : 1 ≤ K := by
    refine (one_le_div (by positivity)).2 (le_trans ?_ htℓ)
    exact mul_le_of_le_one_left ht0.le (by linarith)
  set ρ := δ / (2 * K) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hcard : (N : ℝ) / 4 * ρ ^ j ≤ (smoothWindow N Y).card := by
    refine le_card_smoothWindow (z := (Y : ℝ) ^ (1 - δ)) (X := N) (K := K)
      (Real.one_lt_rpow hY1 h1δ) hρ0.le hρ1 hK0 ?_ ?_ j hN1 le_rfl hj
    · refine le_of_eq ?_
      rw [Real.log_rpow hY0, hK, div_mul_cancel₀ _ (by positivity)]
    · have h : ρ * K = δ / 2 := by
        rw [hρ]
        field_simp
      exact h.le.trans hsum
  set A := smoothWindow (N : ℝ) (Y : ℝ)
  have hmem : ∀ n ∈ A, n ∈ Icc 1 N ∧ N < 4 * n ∧ ∀ p ∈ n.primeFactors, p ≤ Y := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hn
    refine ⟨by rwa [Nat.floor_natCast] at h1, ?_, fun p hp ↦ by exact_mod_cast h3 p hp⟩
    rw [div_lt_iff₀' four_pos] at h2
    exact_mod_cast h2
  have hA0 : (0 : ℝ) < #A := lt_of_lt_of_le (by positivity) hcard
  have hlogA : ℓ - Real.log 4 - ((1 + 2 * δ) * (L / √2) + 2 * √2 * c * (L / u)) ≤
      Real.log #A := by
    have h := Real.log_le_log (by positivity) hcard
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div hN0.ne' four_ne_zero,
      Real.log_pow, ← hℓ] at h
    have hρlog : Real.log ρ = -Real.log (2 * K / δ) := by
      rw [← Real.log_inv, inv_div]
    have := mul_log_div_le (j := j) hL2 hL0 hℓ0 hu hu1 htlow htℓ hδ hδ2 (Nat.cast_nonneg _) hjle
    rw [hρlog] at h
    linarith
  -- random signs on `A`, normalized
  obtain ⟨a, ha1, ha0, hsup⟩ := exists_signs_dirichletSup_le hN3
    (show 1 ≤ Y by exact_mod_cast hY1.le) (fun n hn ↦ (hmem n hn).1) fun n hn ↦ (hmem n hn).2.2
  set M := 6 * √(#A * Y * ℓ) with hM
  have hM0 : 0 < M := by positivity
  have hnorm : ∀ n, ‖(M : ℂ)⁻¹ * a n‖ = M⁻¹ * ‖a n‖ := fun n ↦ by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hM0.le]
  refine ⟨fun n ↦ (M : ℂ)⁻¹ * a n, fun n hn ↦ ?_, ?_, ?_⟩
  · have hnA : n ∈ A := by
      by_contra h
      exact hn (by simp only [ha0 n h, mul_zero])
    exact ⟨(hmem n hnA).2.1, (mem_Icc.1 (hmem n hnA).1).2⟩
  · refine ciSup_le fun t ↦ ?_
    have h : dirichletPoly (fun n ↦ (M : ℂ)⁻¹ * a n) N (t * Complex.I) =
        (M : ℂ)⁻¹ * dirichletPoly a N (t * Complex.I) := by
      rw [dirichletPoly, dirichletPoly, mul_sum]
      exact sum_congr rfl fun n _ ↦ mul_assoc _ _ _
    rw [h, norm_mul, norm_inv, Complex.norm_of_nonneg hM0.le, inv_mul_le_one₀ hM0]
    exact (norm_dirichletPoly_le_dirichletSup a N t).trans hsup
  have hsumA : ∑ n ∈ Icc 1 N, ‖(M : ℂ)⁻¹ * a n‖ = #A / M := by
    rw [← sum_subset (fun n hn ↦ (hmem n hn).1) fun n _ hn ↦ by rw [ha0 n hn, mul_zero, norm_zero],
      sum_congr rfl fun n hn ↦ by rw [hnorm, ha1 n hn, mul_one], sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hsqrtN : √(N : ℝ) = Real.exp (ℓ / 2) := by
    rw [Real.exp_half, hℓ, Real.exp_log hN0]
  have hquot : (#A : ℝ) / M = Real.exp (Real.log #A / 2 - (Real.log 6 + (Real.log Y + u) / 2)) := by
    have h1 : √(#A : ℝ) = Real.exp (Real.log #A / 2) := by
      rw [Real.exp_half, Real.exp_log hA0]
    have h2 : √((Y : ℝ) * ℓ) = Real.exp ((Real.log Y + u) / 2) := by
      rw [Real.exp_half, Real.exp_add, Real.exp_log hY0, hu, Real.exp_log hℓ0]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 6), ← h1, ← h2, hM,
      mul_assoc (#A : ℝ), Real.sqrt_mul hA0.le, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -6 * √((Y : ℝ) * ℓ) * Real.mul_self_sqrt hA0.le
  rw [hsumA, hsqrtN, hquot, ← Real.exp_add, Real.exp_le_exp]
  exact lower_exponent_le hL0 (by linarith) (min_le_right _ _) hcT h2uL
    (h12u.trans (mul_le_mul_of_nonneg_left huL hε.le)) htup hlogA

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
