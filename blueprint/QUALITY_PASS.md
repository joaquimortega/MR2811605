# Quality pass (Tau Ceti filters)

Final pass (23 December 2026) on the finished formalization (tag `proved`), with the guide `GUIDE_quality.md`: three agents on disjoint groups of modules, and a last pass by the coordinator on the duplicates between files.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `BohnenblustHille/`.
* The 40 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in BohnenblustHille` (14 linters): 0 errors in 313 declarations, plus 265 automatically generated ones.
* No line is longer than 100 characters.
* `scripts/check_binders.py BohnenblustHille`: 0 numerals or variables of doubtful type. In the statements of the comparator the variables of type `ℕ` are degrees, numbers of variables, lengths and indices.
* `scripts/check_statements.py scaffold-reviewed .`: two public statements of the reviewed scaffold have changed, both by dropping a hypothesis that is not needed: `1 ≤ n` in `exists_signs_supNorm_le` and `[Finite σ]` in `wiener` (Lemma 3).
* `lake comparator` accepts the 40 theorems (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas, among others: evaluation of a homogeneous polynomial at a scaled point, the degree of its monomials, `(1+1/n)^n ≤ e`, the principal square root, integrals of exponentials, abscissas of convergence (`LSeriesSummable_of_*`) (Mathlib);
  sums of powers of roots of unity, the distance of two products of numbers of modulus at most `1`, `2^Ω(n) ≤ n`, the measure of the circle, integrability on compact spaces (Tau Ceti). `exact?` was tried on 35 statements; 9 attempts ended with a timeout, and the other helpers were compared by
  reading and searching only, so other duplicates cannot be excluded. No library version was found for the independence of the logarithms of the primes, the nets of roots of unity, random signs for finitely many linear forms, Hölder's inequality for finite sums with several weighted factors, and
  Parseval's identity for polynomials on the torus in the form that is used here.
- **Q2, project duplicates.** One lemma each for: the choice of phases and the exchange of sum and integral in (14) and in the multilinear inequality (`sum_sqrt_sum_sq_norm_coeff_le`), `D^{(m-1)/(2m)} √(n/m) ≤ √D` (`rpow_choose_mul_sqrt_div_le`), the modulus of the roots of unity
  (`norm_exp_two_pi_mul_I_div`), the sums over the indices with a fixed entry (`sum_filter_apply_eq`). The lemmas on `√(log x log log x)` are now in `LogScale.lean`.
- **Q3, hypotheses and imports.** The hypotheses that `#lint` reported as unused were removed.
- **Q4, proofs.** Long proofs were split into lemmas that state a step of the blueprint; `BohrRadius.lean` was split into two files. The longest declaration has about 70 lines (`harris`).
- **Q5, names and docstrings.** Every public declaration has a docstring; the module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Section "Implementation notes" in the documents, with the differences between the final proofs and the plan.
