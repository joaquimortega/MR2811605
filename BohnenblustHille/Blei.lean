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

/-- **Lemma 1** (Blei). For every family `(c_i)`, `i ∈ M(m, n)`,
`(∑_i |c_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ ∏_k (∑_{i_k} (∑_{i^k} |c_i|²)^{1/2})^{1/m}`. -/
theorem blei {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 1 ≤ m)
    (c : (Fin m → ι) → ℂ) :
    (∑ i, ‖c i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤
      ∏ k : Fin m, (∑ a : ι, √(∑ i with i k = a, ‖c i‖ ^ 2)) ^ (1 / m : ℝ) := by
  sorry

end BohnenblustHille
