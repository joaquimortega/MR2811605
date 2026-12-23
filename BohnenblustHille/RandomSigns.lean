/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Random signs

A choice of signs that makes finitely many linear forms small at the same time. It is the
probabilistic argument of the inequality of Salem and Zygmund, as an average over a finite set.
-/

@[expose] public noncomputable section

namespace BohnenblustHille

/-- If `∑_a v_w(a)² ≤ V` for the vectors `v_w` of a finite family of at least two vectors, there are
signs `ε_a` with `∑_a ε_a v_w(a) ≤ √(2 V log #s)` for all of them. -/
theorem exists_signs_sum_le {A W : Type*} [Fintype A] {s : Finset W} (hs : 2 ≤ s.card)
    (v : W → A → ℝ) {V : ℝ} (hV : ∀ w ∈ s, ∑ a, v w a ^ 2 ≤ V) :
    ∃ ε : A → ℝ, (∀ a, ε a = 1 ∨ ε a = -1) ∧
      ∀ w ∈ s, ∑ a, ε a * v w a ≤ √(2 * V * Real.log s.card) := by
  sorry

/-- A point of the unit circle is at distance at most `π / G` from a `G`-th root of unity. -/
theorem exists_norm_sub_exp_le {G : ℕ} (hG : 0 < G) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ k : Fin G, ‖z - Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / G)‖ ≤ Real.pi / G := by
  sorry

end BohnenblustHille
