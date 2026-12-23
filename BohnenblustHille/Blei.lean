/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Defs

/-!
# Blei's inequality

Lemma 1 of the paper (R. C. Blei, *Fractional Cartesian products of sets*, Lemma 5.3).
-/

@[expose] public noncomputable section

namespace BohnenblustHille

/-- Separation of the `k`-th index in a sum over `Fin (m + 1) → ι`. -/
theorem sum_insertNth {ι E : Type*} [Fintype ι] [AddCommMonoid E] {m : ℕ} (k : Fin (m + 1))
    (F : (Fin (m + 1) → ι) → E) :
    ∑ i, F i = ∑ a, ∑ i : Fin m → ι, F (k.insertNth (α := fun _ ↦ ι) a i) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ι) k).sum_comp, Fintype.sum_prod_type]
  rfl

section Helpers

open Finset

/-- Hölder's inequality with finitely many factors. -/
private lemma sum_prod_rpow_le {κ ι : Type*} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (w : κ → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    ∑ j, ∏ i, f i j ^ w i ≤ ∏ i, (∑ j, f i j) ^ w i := by
  have hF (i) : 0 ≤ ∑ j, f i j := sum_nonneg fun j _ ↦ hf i j
  by_cases h : ∃ i, ∑ j, f i j = 0
  · obtain ⟨i, hi⟩ := h
    have h0 (j) : f i j = 0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hf i j).1 hi j (mem_univ j)
    rw [sum_eq_zero fun j _ ↦ prod_eq_zero (mem_univ i) (by
      rw [h0, Real.zero_rpow (hw i).ne'])]
    exact prod_nonneg fun i _ ↦ Real.rpow_nonneg (hF i) _
  · have hpos (i) : 0 < ∑ j, f i j := (hF i).lt_of_ne' fun h' ↦ h ⟨i, h'⟩
    have key (j) : ∏ i, f i j ^ w i ≤
        (∏ i, (∑ j, f i j) ^ w i) * ∑ i, w i * (f i j / ∑ j, f i j) := by
      have := Real.geom_mean_le_arith_mean_weighted univ w (fun i ↦ f i j / ∑ j, f i j)
        (fun i _ ↦ (hw i).le) hw1 fun i _ ↦ div_nonneg (hf i j) (hF i)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this
        (prod_nonneg fun i _ ↦ Real.rpow_nonneg (hF i) _))
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← Real.mul_rpow (hF i) (div_nonneg (hf i j) (hF i)), mul_div_cancel₀ _ (hpos i).ne']
    refine (sum_le_sum fun j _ ↦ key j).trans (le_of_eq ?_)
    rw [← mul_sum, sum_comm]
    simp_rw [← mul_sum, ← sum_div, div_self (hpos _).ne', mul_one, hw1]
    ring

/-- Minkowski's inequality in `ℓ²` for finite sums. -/
private lemma sum_sq_sum_le {κ ι : Type*} [Fintype κ] [Fintype ι] (x : κ → ι → ℝ) :
    ∑ j, (∑ a, x a j) ^ 2 ≤ (∑ a, √(∑ j, x a j ^ 2)) ^ 2 := by
  have h := norm_sum_le univ fun a ↦ (WithLp.toLp 2 (x a) : EuclideanSpace ℝ ι)
  simp only [EuclideanSpace.norm_eq, WithLp.ofLp_sum, Finset.sum_apply, Real.norm_eq_abs,
    sq_abs] at h
  exact (Real.sqrt_le_left (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).1 h

variable {ι : Type*} [Fintype ι]

/-- Separation of the first index in a sum over `Fin (m + 1) → ι`. -/
private lemma sum_cons {m : ℕ} (F : (Fin (m + 1) → ι) → ℝ) :
    ∑ i, F i = ∑ j, ∑ i : Fin m → ι, F (Fin.cons j i) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
  rfl

variable [DecidableEq ι]

/-- The power form of Blei's inequality for nonnegative families, by induction on `m`. -/
private lemma blei_aux (m : ℕ) (c : (Fin (m + 1) → ι) → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i ^ (2 * (m + 1) / (m + 2) : ℝ) ≤
      ∏ k, (∑ a, √(∑ i with i k = a, c i ^ 2)) ^ (2 / (m + 2) : ℝ) := by
  induction m with
  | zero =>
    rw [sum_cons, Fin.prod_univ_one,
      show (2 * ((0 : ℕ) + 1) / ((0 : ℕ) + 2) : ℝ) = 1 by norm_num,
      show (2 / ((0 : ℕ) + 2) : ℝ) = 1 by norm_num]
    simp only [Real.rpow_one, Finset.univ_unique, Finset.sum_singleton]
    refine sum_le_sum fun j _ ↦ ?_
    rw [sum_filter, sum_cons]
    simp [Real.sqrt_sq (hc _)]
  | succ m ih =>
    set M : ℝ := (m : ℝ) + 1 with hM
    have hM0 : 0 < M := by positivity
    push_cast
    rw [show 2 * ((m : ℝ) + 1 + 1) / (m + 1 + 2) = 2 * (M + 1) / (M + 2) by rw [hM],
      show (2 : ℝ) / (m + 1 + 2) = 2 / (M + 2) by rw [hM]]
    let A : Fin (m + 1) → ι → ℝ := fun k j ↦
      ∑ a, √(∑ i : Fin (m + 1) → ι with i k = a, c (Fin.cons j i) ^ 2)
    let Y : ι → ℝ := fun j ↦ √(∑ i : Fin (m + 1) → ι, c (Fin.cons j i) ^ 2)
    have hA (k j) : 0 ≤ A k j := sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hY (j) : 0 ≤ Y j := Real.sqrt_nonneg _
    -- steps 1 and 2: interpolation and induction, for fixed `j`
    have h12 (j : ι) : ∑ i : Fin (m + 1) → ι, c (Fin.cons j i) ^ (2 * (M + 1) / (M + 2)) ≤
        ∏ o : Option (Fin (m + 1)), (o.elim (Y j) fun k ↦ A k j ^ 2) ^
          (o.elim (2 / (M + 2)) fun _ ↦ 1 / (M + 2)) := by
      have hd (i : Fin (m + 1) → ι) : 0 ≤ c (Fin.cons j i) := hc _
      have h1 := sum_prod_rpow_le (κ := Fin 2)
        ![fun i : Fin (m + 1) → ι ↦ c (Fin.cons j i) ^ (2 * M / (M + 1)),
          fun i ↦ c (Fin.cons j i) ^ 2]
        (by intro k i; fin_cases k
            · exact Real.rpow_nonneg (hd i) _
            · exact sq_nonneg _)
        ![(M + 1) / (M + 2), 1 / (M + 2)]
        (by intro k; fin_cases k <;> exact div_pos (by positivity) (by positivity))
        (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp
            ring)
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have h2 := ih (fun i ↦ c (Fin.cons j i)) hd
      rw [show 2 * ((m : ℝ) + 1) / (m + 2) = 2 * M / (M + 1) by rw [hM]; ring,
        show (2 : ℝ) / (m + 2) = 2 / (M + 1) by rw [hM]; ring] at h2
      calc _ = ∑ i : Fin (m + 1) → ι, (c (Fin.cons j i) ^ (2 * M / (M + 1))) ^
            ((M + 1) / (M + 2)) * (c (Fin.cons j i) ^ 2) ^ (1 / (M + 2)) := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hd i), ← Real.rpow_mul (hd i),
              ← Real.rpow_add_of_nonneg (hd i) (by positivity) (by positivity)]
            congr 1
            push_cast
            field_simp
        _ ≤ _ := h1
        _ ≤ (∏ k, A k j ^ (2 / (M + 1))) ^ ((M + 1) / (M + 2)) * (Y j ^ 2) ^ (1 / (M + 2)) := by
            rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
            gcongr
            exact sum_nonneg fun i _ ↦ Real.rpow_nonneg (hd i) _
        _ = _ := by
            rw [Fintype.prod_option, mul_comm]
            simp only [Option.elim]
            rw [← Real.finsetProd_rpow _ _ fun k _ ↦ Real.rpow_nonneg (hA k j) _]
            congr 1
            · rw [← Real.rpow_natCast, ← Real.rpow_mul (hY j)]
              congr 1
              push_cast
              ring
            · refine prod_congr rfl fun k _ ↦ ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul (hA k j), ← Real.rpow_mul (hA k j)]
              congr 1
              push_cast
              field_simp
    -- step 4: Minkowski
    have h4 (k : Fin (m + 1)) : ∑ j, A k j ^ 2 ≤
        (∑ a, √(∑ i : Fin (m + 2) → ι with i k.succ = a, c i ^ 2)) ^ 2 := by
      refine (sum_sq_sum_le _).trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [sum_filter, sum_cons]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), sum_filter]
      simp
    have h4' : ∑ j, Y j = ∑ a, √(∑ i : Fin (m + 2) → ι with i 0 = a, c i ^ 2) := by
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [Y]
      congr 1
      rw [sum_filter, sum_cons (m := m + 1), sum_eq_single a]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    -- step 3: Hölder in `j`
    rw [sum_cons]
    refine (sum_le_sum fun j _ ↦ h12 j).trans ((sum_prod_rpow_le
      (fun (o : Option (Fin (m + 1))) j ↦ o.elim (Y j) fun k ↦ A k j ^ 2) ?_ _ ?_ ?_).trans ?_)
    · rintro (_ | k) j
      · exact hY j
      · exact sq_nonneg _
    · rintro (_ | k) <;> simp only [Option.elim] <;> positivity
    · rw [Fintype.sum_option]
      simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← hM]
      field_simp
      ring
    · rw [Fintype.prod_option, Fin.prod_univ_succ (n := m + 1)]
      simp only [Option.elim]
      rw [h4']
      gcongr with k _
      refine (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) (h4 k)
        (by positivity)).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
      congr 1
      push_cast
      ring

end Helpers

/-- **Lemma 1** (Blei). For every family `(c_i)`, `i ∈ M(m, n)`,
`(∑_i |c_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ ∏_k (∑_{i_k} (∑_{i^k} |c_i|²)^{1/2})^{1/m}`. -/
theorem blei {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : (Fin m → ι) → ℂ) :
    (∑ i, ‖c i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      ∏ k : Fin m, (∑ a : ι, √(∑ i with i k = a, ‖c i‖ ^ 2)) ^ (1 / m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := blei_aux m (fun i ↦ ‖c i‖) fun _ ↦ norm_nonneg _
    have h' := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h
      (show (0 : ℝ) ≤ ((m + 1 : ℕ) + 1) / (2 * (m + 1 : ℕ)) by positivity)
    rw [← Real.finsetProd_rpow _ _ fun k _ ↦ by positivity] at h'
    push_cast at h' ⊢
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at h' ⊢
    refine h'.trans (le_of_eq (Finset.prod_congr rfl fun k _ ↦ ?_))
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    congr 1
    field_simp

end BohnenblustHille
