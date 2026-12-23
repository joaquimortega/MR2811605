/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Blei
public import BohnenblustHille.Bayart

/-!
# The multilinear inequality

The inequality (1) of Bohnenblust and Hille for `m`-linear forms, with the constant
`C_m ≤ (√2)^{m-1}` of Davie and Kaijser, (2). The paper quotes it in the introduction, and does not
use it; here it follows from Lemmas 1 and 2. For `m = 2` it is Littlewood's `4/3`-inequality.
-/

@[expose] public noncomputable section

namespace BohnenblustHille

/-- **Inequalities (1) and (2)**: if the `m`-linear form with coefficients `b_i` is bounded by `M`
on the polydiscs, then `(∑ |b_i|^{2m/(m+1)})^{(m+1)/(2m)} ≤ (√2)^{m-1} M`. -/
theorem bohnenblustHille_multilinear {σ : Type*} [Fintype σ] {m : ℕ} (hm : 1 ≤ m)
    (b : (Fin m → σ) → ℂ) {M : ℝ}
    (hM : ∀ z : Fin m → σ → ℂ, (∀ k i, ‖z k i‖ < 1) → ‖∑ i, b i * ∏ k, z k (i k)‖ ≤ M) :
    (∑ i, ‖b i‖ ^ (2 * m / (m + 1) : ℝ)) ^ ((m + 1) / (2 * m) : ℝ) ≤ √2 ^ (m - 1) * M := by
  sorry

/-- **Littlewood's `4/3`-inequality**, with the constant `√2`. -/
theorem littlewood_four_thirds {σ : Type*} [Fintype σ] (b : σ → σ → ℂ) {M : ℝ}
    (hM : ∀ z w : σ → ℂ, (∀ i, ‖z i‖ < 1) → (∀ i, ‖w i‖ < 1) →
      ‖∑ i, ∑ j, b i j * (z i * w j)‖ ≤ M) :
    (∑ i, ∑ j, ‖b i j‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ √2 * M := by
  sorry

end BohnenblustHille
