/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import BohnenblustHille.Polydisc

/-!
# Bohr's correspondence

Following Bohr, `n^{-s}` is a monomial in the variables `p^{-s}`, `p` prime. Instead of polynomials
in these variables we use the completely multiplicative functions `χ : ℕ →*₀ ℂ`, which are given by
their values at the primes. The sup norm of a Dirichlet polynomial on the imaginary axis is its
sup norm for all the `χ` with `|χ(p)| ≤ 1`; this is Kronecker's theorem.
-/

open Finset

@[expose] public noncomputable section

namespace BohnenblustHille

/-- The completely multiplicative function with given values at the primes. -/
theorem exists_monoidWithZeroHom_apply_prime (u : ℕ → ℂ) :
    ∃ χ : ℕ →*₀ ℂ, (∀ p, p.Prime → χ p = u p) ∧
      ∀ n, n ≠ 0 → χ n = n.factorization.prod fun p k ↦ u p ^ k := by
  sorry

theorem bddAbove_range_norm_dirichletPoly (a : ℕ → ℂ) (N : ℕ) :
    BddAbove (Set.range fun t : ℝ ↦ ‖dirichletPoly a N (t * Complex.I)‖) := by
  sorry

theorem norm_dirichletPoly_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖dirichletPoly a N (t * Complex.I)‖ ≤ dirichletSup a N := by
  sorry

theorem dirichletSup_nonneg (a : ℕ → ℂ) (N : ℕ) : 0 ≤ dirichletSup a N := by
  sorry

/-- **Bohr's correspondence**: `|∑_{n ≤ N} a_n χ(n)| ≤ sup_t |∑_{n ≤ N} a_n n^{-it}|` for every
completely multiplicative `χ` with `|χ(p)| ≤ 1`. -/
theorem norm_sum_mul_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (χ : ℕ →*₀ ℂ)
    (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N, a n * χ n‖ ≤ dirichletSup a N := by
  sorry

/-- A Dirichlet polynomial is bounded in the right half-plane by its norm on the imaginary axis. -/
theorem norm_dirichletPoly_le_of_re_nonneg (a : ℕ → ℂ) (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖dirichletPoly a N s‖ ≤ dirichletSup a N := by
  sorry

/-- **Projections.** If `g` is completely additive with values in `ℕ`, the part of the Dirichlet
polynomial with `g(n) = c` satisfies the same bound. -/
theorem norm_sum_filter_mul_le_dirichletSup (a : ℕ → ℂ) (N : ℕ) (g : ℕ → ℕ)
    (hg : ∀ m n, m ≠ 0 → n ≠ 0 → g (m * n) = g m + g n) (c : ℕ) (χ : ℕ →*₀ ℂ)
    (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N with g n = c, a n * χ n‖ ≤ dirichletSup a N := by
  sorry

/-- The same for finitely many completely additive functions. -/
theorem norm_sum_filter_forall_mul_le_dirichletSup {ι : Type*} (S : Finset ι) (a : ℕ → ℂ)
    (N : ℕ) (g : ι → ℕ → ℕ) (hg : ∀ i ∈ S, ∀ m n, m ≠ 0 → n ≠ 0 → g i (m * n) = g i m + g i n)
    (c : ι → ℕ) (χ : ℕ →*₀ ℂ) (hχ : ∀ p, p.Prime → ‖χ p‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N with ∀ i ∈ S, g i n = c i, a n * χ n‖ ≤ dirichletSup a N := by
  sorry

/-- `|a_n| ≤ ‖∑_{n ≤ N} a_n n^{-s}‖_∞`. -/
theorem norm_coeff_le_dirichletSup (a : ℕ → ℂ) {n N : ℕ} (hn : n ∈ Icc 1 N) :
    ‖a n‖ ≤ dirichletSup a N := by
  sorry

/-- The infimum in the definition of `S(N)` is attained: `∑ |a_n| ≤ S(N) ‖Q‖_∞`. -/
theorem isLeast_dirichletSidon (N : ℕ) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ a : ℕ → ℂ, ∑ n ∈ Icc 1 N, ‖a n‖ ≤ C * dirichletSup a N}
      (dirichletSidon N) := by
  sorry

theorem sum_norm_le_dirichletSidon_mul (a : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖a n‖ ≤ dirichletSidon N * dirichletSup a N := by
  sorry

end BohnenblustHille
