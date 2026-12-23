/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.MainTheorem
public import BohnenblustHille.BohrCorrespondence
public import BohnenblustHille.SmoothNumbers

/-!
# The Sidon constant of `{log n : n ≤ N}`: upper estimate

The upper estimate in Theorem 3, with the method of Konyagin and Queffélec and of R. de la Bretèche:
the integers `n ≤ N` are written `n = k l`, where the prime factors of `k` are small and those of
`l` are large, and Theorem 1 is applied to the polynomials of the parts `l` with `m` prime factors.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.Omega

@[expose] public noncomputable section

namespace BohnenblustHille

/-- Theorem 1 and Hölder's inequality for the terms `n = k l` of a Dirichlet polynomial, with `k`
fixed with prime factors `≤ w`, and `l` with `m` prime factors, all `> w`; `D` is a bound for the
number of these `l ≤ N / k`. -/
theorem sum_norm_rough_le (a : ℕ → ℂ) {N w k m : ℕ} (hk : k ∈ Icc 1 N)
    (hkw : ∀ p ∈ k.primeFactors, p ≤ w) (hm : 1 ≤ m) {D : ℝ}
    (hD : ((#{l ∈ Icc 1 (N / k) | Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p} : ℕ) : ℝ) ≤ D) :
    ∑ l ∈ Icc 1 (N / k) with (Ω l = m ∧ ∀ p ∈ l.primeFactors, w < p), ‖a (k * l)‖ ≤
      Real.exp 1 * √m * √2 ^ m * D ^ (((m : ℝ) - 1) / (2 * m)) * dirichletSup a N := by
  sorry

/-- **Theorem 3, upper estimate**: for every `ε > 0`,
`S(N) ≤ √N exp((-1/√2 + ε) √(log N log log N))` for `N` large. -/
theorem eventually_dirichletSidon_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      dirichletSidon N ≤ √N * Real.exp ((-(1 / √2) + ε) * logScale N) := by
  sorry

end BohnenblustHille
