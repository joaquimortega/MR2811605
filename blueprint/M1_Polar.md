# M1. The symmetric multilinear form (`Polar.lean`), Section 2
`indexExponent i = Σ_k single (i k) 1`; `|i| = classCard i`; `b_i = c_{[i]}/|i|` = `polarCoeff`.
1. **i ∼ j ⇔ same monomial**: `indexExponent i = Multiset.toFinsupp (univ.val.map i)`; two functions on `Fin m` with the same multiset of values differ by a permutation (`List.Perm`/`Tuple`-lemmas, e.g. `Multiset.map_univ_val_equiv`, `List.ofFn` and `Equiv.Perm.ofFn_comp_perm`, `List.perm_ofFn_iff`…; or induction).
   So `classCard i = #{j | indexExponent j = indexExponent i}` (σ finite), and it is positive.
2. **|i| ≤ m |i^k|** (here `m+1`): map `j ∼ i` to (l, j without its l-th entry), where l is a position with `j l = i k` (it exists, because j is a rearrangement of i; choose one). The second entry is equivalent to `i^k` since its exponent is `indexExponent i - single (i k) 1`. Injective: j is recovered by inserting `i k` in the position l (`Fin.insertNth_removeNth`).
3. **Sums** (`sum_support_eq_sum_index`): group the indices i by `α = indexExponent i`, which has degree m; the fibre of α has `|i|` elements, so `Σ_{i in the fibre} |i|⁻¹ F(α) = F(α)`; every α of degree m has a nonempty fibre; terms with `P.coeff α = 0` vanish. (`Finset.sum_fiberwise_of_maps_to`.)
4. **Symmetry**: reindex the sum over i by `i ↦ i ∘ τ`; `polarCoeff` depends only on the class. **Diagonal**: 3 with `F α = a_α ∏ z^α` and `∏_k z(i k) = z^{indexExponent i}`.
5. **Harris (13)**. Let `P_t = P(Σ_j t_j z⁽ʲ⁾)`, t ∈ ℂ^k. By 4 and multilinearity (`Finset.prod_univ_sum`), `P(Σ t_j z⁽ʲ⁾) = Σ_{h : Fin m → Fin k} t_{h(1)}⋯t_{h(m)} B(z^{h(1)},…,z^{h(m)})`; this is a homogeneous polynomial Q of degree m in t.
   By symmetry of B and 1, all h with the exponent μ (that is `μ_j = #{l | h l = j}`) give the same value `B(z ∘ g)`, and their number is the multinomial coefficient `m!/∏ μ_j!`. So the coefficient of `t^μ` in Q is `m!/∏μ_j! · B(z∘g)`.
   Let `r_j = μ_j/m` (m ≥ 1; m = 0 is trivial: both sides are |a_0|). For `|t_j| ≤ 1` the point `Σ_j r_j t_j z⁽ʲ⁾` is in the closed polydisc, because `Σ r_j = 1`; so `|Q(r t)| ≤ ‖P‖` and by `norm_coeff_le_supNorm` for the polynomial `t ↦ Q(r t)` in k variables, `(m!/∏μ_j!) |B| ∏ r_j^{μ_j} ≤ ‖P‖`.
   If `μ_j = 0` then `r_j^{μ_j} = 0^0 = 1`: no problem, and no Cauchy estimate on a circle of radius 0 is needed. Rearranged: `|B| ≤ ∏ μ_j!/m! · ∏ (m/μ_j)^{μ_j} ‖P‖`, which is (13).
   Implementation: build Q as an `MvPolynomial (Fin k) ℂ`: `Q = Σ_h C(B(z∘h)·∏ r_{h l}) * ∏ X_{h l}`; its coefficient at `indexExponent g` is a sum over the class of g, with `classCard g` equal terms; and `classCard g * ∏ (μ j)! = m!` (orbit counting; `Multiset.multinomial`, `Nat.multinomial`, `Finset.sum_pow` compared at a point, or a stabilizer argument. Alternative: apply `Finset.sum_pow_eq_sum_piAntidiag` to
   `(Σ X_j)^m = Σ_h ∏_l X_{h l}` and compare coefficients).
6. **Case used in Theorem 1**: k = 2, μ = (m-1, 1): `(m-1)!/(m-1)^{m-1} · m^m/m! = (m/(m-1))^{m-1} = (1 + 1/(m-1))^{m-1}`.

**Additions of the referee rv1** (where they differ from the text above, follow these).
The coefficient argument in item 5 is right in every detail (including `μ_j = 0`, and `Σ r_j ≤ 1`, which also covers m = 0). The following make M1 short; all are compiled in the store.
   - `exists_perm_comp_eq_iff` is `Sym.ofFn_eq_ofFn_iff.symm.trans Sym.sum_single_eq_sum_single_iff.symm` (`TauCeti.Data.Sym.Basic`). `List.perm_ofFn_iff` does not exist; `Sym.ofFn_surjective` gives an index for every exponent of degree m.
   - `classCard g * ∏ (μ j)! = m!`: `TauCeti.natCard_orbit_mul_natCard_fiberSubgroup`, `TauCeti.natCard_fiberSubgroup` and `TauCeti.mem_orbit_domMulAct_iff` (`TauCeti.GroupTheory.Perm.FiberSubgroup`). The routes through `Multiset.multinomial` or `Finset.sum_pow_eq_sum_piAntidiag` are longer.

## Implementation notes
- Item 1 is `Sym.ofFn_eq_ofFn_iff` with `Sym.sum_single_eq_sum_single_iff`; the orbit count of item 5 is the orbit-stabilizer lemma of Tau Ceti `GroupTheory/Perm/FiberSubgroup`.
- The polynomial Q of item 5 is the sum of the monomials `t^{h}` with coefficient `B(z∘h) ∏_l r_{h l}`; its norm is bounded on the torus by the maximum principle.
- `norm_polarForm_update_le` holds without the hypothesis m ≥ 2.
