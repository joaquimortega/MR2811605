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

@[expose] public noncomputable section

namespace BohnenblustHille

/-- Random signs on a set `A` of `y`-smooth integers `≤ N`: the norm is at most
`6 √(#A y log N)`. -/
theorem exists_signs_dirichletSup_le {N y : ℕ} (hN : 3 ≤ N) (hy : 1 ≤ y) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hAy : ∀ n ∈ A, ∀ p ∈ n.primeFactors, p ≤ y) :
    ∃ a : ℕ → ℂ, (∀ n ∈ A, ‖a n‖ = 1) ∧ (∀ n ∉ A, a n = 0) ∧
      dirichletSup a N ≤ 6 * √(#A * y * Real.log N) := by
  sorry

/-- **The polynomials of R. de la Bretèche.** For every `ε > 0` and `N` large there is a Dirichlet
polynomial `Q` with coefficients in `(N/4, N]`, `‖Q‖_∞ ≤ 1` and
`∑ |a_n| ≥ √N exp(-(1/√2 + ε) √(log N log log N))`. -/
theorem eventually_exists_dirichletSup_le_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ a : ℕ → ℂ, (∀ n, a n ≠ 0 → N < 4 * n ∧ n ≤ N) ∧
      dirichletSup a N ≤ 1 ∧
      √N * Real.exp (-(1 / √2 + ε) * logScale N) ≤ ∑ n ∈ Icc 1 N, ‖a n‖ := by
  sorry

/-- **Theorem 3, lower estimate**: for every `ε > 0`,
`S(N) ≥ √N exp((-1/√2 - ε) √(log N log log N))` for `N` large. -/
theorem eventually_le_dirichletSidon {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      √N * Real.exp ((-(1 / √2) - ε) * logScale N) ≤ dirichletSidon N := by
  sorry

/-- **Theorem 3**: `S(N) = √N exp((-1/√2 + o(1)) √(log N log log N))` when `N → ∞`. -/
theorem theorem3 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      dirichletSidon N =
        √N * Real.exp ((-(1 / √2) + ε N) * √(Real.log N * Real.log (Real.log N))) := by
  sorry

end BohnenblustHille
