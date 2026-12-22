import StatementAppendix
import InvSubset.Dynamics.Criterion

/-!
# Blocks: the power basis, the constants `κ, κ'`, and Hankel forms (paper §2.1, Lemma 2.3)

Paper labels: `lem:hankel` (Lemma 2.3), "Hankel forms on blocks" (Section 2.1).

Paper (`inverse_hyp.tex`), Section 2.1 "Hankel forms on blocks":

> A *block* is a triple `(K,t,e)`, where `K` is a complex Hilbert space of finite dimension `d ≥ 1`,
> `t` is a nilpotent operator on `K`, and `e` is a cyclic vector for `t` with `‖e‖ = 1`; thus
> `e, te, …, t^{d-1}e` is a basis of `K` and `t^d = 0`. […] Let `ξ_0, …, ξ_{d-1}` be the coordinate
> functionals of this basis, so that `v = Σ_{i<d} ξ_i(v) tⁱe`, and put `κ = Σ_{i<d} ‖ξ_i‖`,
> `κ' = Σ_{i<d} ‖tⁱe‖`. If a linear map `A` from `K` into a normed space satisfies `‖A tⁱe‖ ≤ C` for
> all `i < d`, then `‖A‖ ≤ κC`. For a polynomial `p(z) = Σ_j p_j z^j` we write `|p|₁ = Σ_j |p_j|`;
> thus `|pp'|₁ ≤ |p|₁ |p'|₁` for polynomials `p, p'`.
>
> **Lemma 2.3.** Let `(K,t,e)` be a block of dimension `d`.
> (a) If `β` is a bilinear form on `K` balanced for `t`, then `β(tⁱe, tʲe) = ψ_{i+j}` for
>     `0 ≤ i, j < d`, where `ψ_m = β(e, tᵐe)`; in particular `ψ_m = 0` for `m ≥ d`, and `β` is
>     symmetric.
> (b) Conversely, for every `(ψ_0, …, ψ_{d-1}) ∈ ℂ^d`, extended by `ψ_m = 0` for `m ≥ d`, the formula
>     `β(tⁱe, tʲe) = ψ_{i+j}` `(0 ≤ i, j < d)` defines a bilinear form on `K` which is balanced for `t`.
> (c) In the situation of (b), put `ψ(p) = Σ_m p_m ψ_m` for `p = Σ_m p_m zᵐ ∈ ℂ[z]`. Then
>     `β(p(t)e, p'(t)e) = ψ(pp')` for all polynomials `p, p'`.
>
> We call `ψ` the *symbol* of `β`, and `β` the *Hankel form* with symbol `ψ`.

Lean names.
* `IsBlock.powBasis`: the basis `i ↦ tⁱe` of a block; `IsBlock.pow_apply_eq_zero`: `tᵐe = 0` for
  `m ≥ d`.
* `IsBlock.kappa`, `IsBlock.kappa'`, `IsBlock.opNorm_le_kappa_mul` (the remark `‖A‖ ≤ κC`),
  `IsBlock.sum_norm_repr_le_kappa` (`Σ_i |ξ_i(v)| ≤ κ‖v‖`), `IsBlock.norm_pow_apply_le_kappa'`.
* (a): `symbolOf`, `IsBalanced.apply_pow_pow_eq_symbol` (for all `i, j ∈ ℕ`, which contains the
  paper's `i, j < d`), `IsBalanced.symbolOf_eq_zero`, `IsBalanced.symm_of_isBlock`.
* (b): `truncSymbol`, `hankelForm`, `hankelForm_apply_pow`, `hankelForm_isBalanced`,
  `symbolOf_hankelForm`.
* (c): `symbolEval` (the functional `p ↦ Σ_m p_m ψ_m`), `IsBalanced.apply_aeval_aeval` (for *every*
  balanced form, with its own symbol; this contains the paper's (c)), `hankelForm_apply_aeval_aeval`.
  The paper's second polynomial `p'` is `r` in Lean.

Deviation (DEVIATIONS R7): the paper's symbol is a tuple `(ψ_0, …, ψ_{d-1})` extended by zero; Lean
takes any `ψ : ℕ → ℂ` and truncates it (`truncSymbol d ψ`), which is the same data. `‖e‖ = 1` is not
used and not assumed.
-/

open Polynomial Module

noncomputable section

namespace InvSubset

section PowBasis

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : K →L[ℂ] K} {e : K} {d : ℕ}

theorem IsBlock.linearIndependent (hb : IsBlock t e d) :
    LinearIndependent ℂ (fun i : Fin d => (t ^ (i : ℕ)) e) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank hb.2.2.2.ge (by simp [hb.2.1])

/-- The basis `e, te, …, t^{d-1}e` of a block. -/
def IsBlock.powBasis (hb : IsBlock t e d) : Basis (Fin d) ℂ K :=
  Basis.mk hb.linearIndependent hb.2.2.2.ge

@[simp] theorem IsBlock.powBasis_apply (hb : IsBlock t e d) (i : Fin d) :
    hb.powBasis i = (t ^ (i : ℕ)) e :=
  Basis.mk_apply _ _ _

theorem IsBlock.finiteDimensional (hb : IsBlock t e d) : FiniteDimensional ℂ K :=
  Module.Finite.of_basis hb.powBasis

/-- `tᵐe = 0` for `m ≥ d`. -/
theorem IsBlock.pow_apply_eq_zero (hb : IsBlock t e d) {m : ℕ} (hm : d ≤ m) : (t ^ m) e = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, hb.2.2.1, zero_mul]; rfl

end PowBasis

/-! ### The constants `κ` and `κ'` -/

section Kappa

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {t : K →L[ℂ] K} {e : K} {d : ℕ}

/-- `κ = Σ_{i<d} ‖ξ_i‖`, the coordinate functionals `ξ_i` of the basis `(tⁱe)` taken as operators. -/
def IsBlock.kappa (hb : IsBlock t e d) : ℝ :=
  ∑ i, ‖LinearMap.toContinuousLinearMap (hb.powBasis.coord i)‖

/-- `κ' = Σ_{i<d} ‖tⁱe‖`. -/
def IsBlock.kappa' (_hb : IsBlock t e d) : ℝ :=
  ∑ i : Fin d, ‖(t ^ (i : ℕ)) e‖

theorem IsBlock.kappa_nonneg (hb : IsBlock t e d) : 0 ≤ hb.kappa :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [FiniteDimensional ℂ K] in
theorem IsBlock.norm_pow_apply_le_kappa' (hb : IsBlock t e d) (i : Fin d) :
    ‖(t ^ (i : ℕ)) e‖ ≤ hb.kappa' :=
  Finset.single_le_sum (f := fun i : Fin d => ‖(t ^ (i : ℕ)) e‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)

/-- `Σ_i |ξ_i(v)| ≤ κ‖v‖`. -/
theorem IsBlock.sum_norm_repr_le_kappa (hb : IsBlock t e d) (v : K) :
    ∑ i, ‖hb.powBasis.repr v i‖ ≤ hb.kappa * ‖v‖ := by
  rw [IsBlock.kappa, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := (LinearMap.toContinuousLinearMap (hb.powBasis.coord i)).le_opNorm v
  simpa using this

/-- The remark before Lemma 2.3: if `‖A tⁱe‖ ≤ C` for all `i < d`, then `‖A‖ ≤ κC`. -/
theorem IsBlock.opNorm_le_kappa_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hb : IsBlock t e d) (A : K →L[ℂ] F) {C : ℝ} (hC : ∀ i : Fin d, ‖A ((t ^ (i : ℕ)) e)‖ ≤ C) :
    ‖A‖ ≤ hb.kappa * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, hb.1⟩)
  refine A.opNorm_le_bound (mul_nonneg hb.kappa_nonneg hC0) fun v => ?_
  conv_lhs => rw [← hb.powBasis.sum_repr v]
  rw [map_sum]
  calc ‖∑ i, A (hb.powBasis.repr v i • hb.powBasis i)‖
      ≤ ∑ i, ‖hb.powBasis.repr v i‖ * C := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [map_smul, norm_smul, hb.powBasis_apply]
        exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _)
    _ = (∑ i, ‖hb.powBasis.repr v i‖) * C := by rw [Finset.sum_mul]
    _ ≤ hb.kappa * ‖v‖ * C := mul_le_mul_of_nonneg_right (hb.sum_norm_repr_le_kappa v) hC0
    _ = hb.kappa * C * ‖v‖ := by ring

end Kappa

/-! ### Lemma 2.3 -/

section Hankel

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {t : K →L[ℂ] K} {e : K} {d : ℕ}

theorem clm_mul_apply (f g : K →L[ℂ] K) (x : K) : (f * g) x = f (g x) := rfl

theorem clm_one_apply (x : K) : (1 : K →L[ℂ] K) x = x := rfl

/-- The symbol `ψ_m = β(e, tᵐe)` of a bilinear form with respect to `(t, e)`. -/
def symbolOf (β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (t : K →L[ℂ] K) (e : K) (m : ℕ) : ℂ :=
  β e ((t ^ m) e)

/-- A balanced form moves powers of `t` across: `β(tⁱx, tʲy) = β(x, t^{i+j}y)`. -/
theorem IsBalanced.apply_pow_pow {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t) (i j : ℕ)
    (x y : K) : β ((t ^ i) x) ((t ^ j) y) = β x ((t ^ (i + j)) y) := by
  have := hβ.iterate i x ((t ^ j) y)
  rw [iterate_eq_pow] at this
  rw [this, pow_add]
  rfl

/-- **Lemma 2.3(a)**, first assertion (for all `i, j ∈ ℕ`). -/
theorem IsBalanced.apply_pow_pow_eq_symbol {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t)
    (i j : ℕ) : β ((t ^ i) e) ((t ^ j) e) = symbolOf β t e (i + j) :=
  hβ.apply_pow_pow i j e e

/-- **Lemma 2.3(a)**: `ψ_m = 0` for `m ≥ d`. -/
theorem IsBalanced.symbolOf_eq_zero {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hb : IsBlock t e d) {m : ℕ}
    (hm : d ≤ m) : symbolOf β t e m = 0 := by
  rw [symbolOf, hb.pow_apply_eq_zero hm, map_zero]

/-- **Lemma 2.3(a)**: a form balanced for `t` on a block is symmetric. -/
theorem IsBalanced.symm_of_isBlock {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t)
    (hb : IsBlock t e d) (x y : K) : β x y = β y x := by
  have h : β = β.flip := by
    refine LinearMap.ext_basis hb.powBasis hb.powBasis fun i j => ?_
    rw [LinearMap.flip_apply, hb.powBasis_apply, hb.powBasis_apply,
      hβ.apply_pow_pow_eq_symbol, hβ.apply_pow_pow_eq_symbol, add_comm]
  exact LinearMap.congr_fun₂ h x y

/-- The symbol `ψ` truncated to `ψ_m = 0` for `m ≥ d` (paper: "extended by `ψ_m = 0`"). -/
def truncSymbol (d : ℕ) (ψ : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m < d then ψ m else 0

theorem truncSymbol_of_lt {d m : ℕ} (ψ : ℕ → ℂ) (h : m < d) : truncSymbol d ψ m = ψ m :=
  by simp [truncSymbol, h]

theorem truncSymbol_of_le {d m : ℕ} (ψ : ℕ → ℂ) (h : d ≤ m) : truncSymbol d ψ m = 0 :=
  by simp [truncSymbol, not_lt.2 h]

/-- **Lemma 2.3(b)**: the Hankel form with symbol `ψ` (truncated at `d`) on the block `(K, t, e)`,
defined on the basis `(tⁱe)` by `β(tⁱe, tʲe) = ψ_{i+j}`. -/
def hankelForm (hb : IsBlock t e d) (ψ : ℕ → ℂ) : K →ₗ[ℂ] K →ₗ[ℂ] ℂ :=
  Matrix.toLinearMap₂ hb.powBasis hb.powBasis
    (Matrix.of fun i j : Fin d => truncSymbol d ψ ((i : ℕ) + j))

/-- **Lemma 2.3(b)**: the defining formula, for all `i, j ∈ ℕ` (both sides vanish when `i ≥ d` or
`j ≥ d`). -/
theorem hankelForm_apply_pow (hb : IsBlock t e d) (ψ : ℕ → ℂ) (i j : ℕ) :
    hankelForm hb ψ ((t ^ i) e) ((t ^ j) e) = truncSymbol d ψ (i + j) := by
  by_cases hi : i < d
  · by_cases hj : j < d
    · have := Matrix.toLinearMap₂_apply_basis hb.powBasis hb.powBasis
        (Matrix.of fun i j : Fin d => truncSymbol d ψ ((i : ℕ) + j)) ⟨i, hi⟩ ⟨j, hj⟩
      simpa [hankelForm] using this
    · rw [hb.pow_apply_eq_zero (not_lt.1 hj), map_zero, truncSymbol_of_le]
      omega
  · rw [hb.pow_apply_eq_zero (not_lt.1 hi), map_zero, LinearMap.zero_apply, truncSymbol_of_le]
    omega

/-- **Lemma 2.3(b)**: the Hankel form is balanced for `t`. -/
theorem hankelForm_isBalanced (hb : IsBlock t e d) (ψ : ℕ → ℂ) :
    IsBalanced (hankelForm hb ψ) t := by
  have h : (hankelForm hb ψ).comp (t : K →ₗ[ℂ] K) =
      (hankelForm hb ψ).compl₂ (t : K →ₗ[ℂ] K) := by
    refine LinearMap.ext_basis hb.powBasis hb.powBasis fun i j => ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe,
      hb.powBasis_apply]
    rw [← clm_mul_apply, ← clm_mul_apply, ← pow_succ', ← pow_succ', hankelForm_apply_pow,
      hankelForm_apply_pow]
    congr 1
    omega
  intro x y
  exact LinearMap.congr_fun₂ h x y

/-- The symbol of the Hankel form with symbol `ψ` is the truncation of `ψ`. -/
theorem symbolOf_hankelForm (hb : IsBlock t e d) (ψ : ℕ → ℂ) :
    symbolOf (hankelForm hb ψ) t e = truncSymbol d ψ := by
  funext m
  have := hankelForm_apply_pow hb ψ 0 m
  rwa [pow_zero, clm_one_apply, zero_add] at this

/-- The functional `ψ(p) = Σ_m p_m ψ_m` on `ℂ[z]` (paper Lemma 2.3(c)). -/
def symbolEval (ψ : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun m => ψ m • LinearMap.id

theorem symbolEval_apply (ψ : ℕ → ℂ) (p : ℂ[X]) :
    symbolEval ψ p = p.sum fun m a => ψ m * a := by
  simp [symbolEval, Polynomial.lsum_apply]

@[simp] theorem symbolEval_monomial (ψ : ℕ → ℂ) (n : ℕ) (a : ℂ) :
    symbolEval ψ (monomial n a) = a * ψ n := by
  rw [symbolEval_apply, sum_monomial_index _ _ (by simp), mul_comm]

/-- `ψ(zᵐ) = ψ_m`. -/
theorem symbolEval_X_pow (ψ : ℕ → ℂ) (m : ℕ) : symbolEval ψ (X ^ m) = ψ m := by
  rw [← monomial_one_right_eq_X_pow, symbolEval_monomial, one_mul]

/-- `‖ψ(p)‖ ≤ |p|₁ · sup_m ‖ψ_m‖`. -/
theorem norm_symbolEval_le (ψ : ℕ → ℂ) {C : ℝ} (hC : ∀ m, ‖ψ m‖ ≤ C) (p : ℂ[X]) :
    ‖symbolEval ψ p‖ ≤ l1 p * C := by
  rw [symbolEval_apply, Polynomial.sum_def, l1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hC m) (norm_nonneg _)

/-- **Lemma 2.3(c)**, for every balanced form with its own symbol `ψ_m = β(e, tᵐe)`:
`β(p(t)e, r(t)e) = ψ(pr)`. -/
theorem IsBalanced.apply_aeval_aeval {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t)
    (p r : ℂ[X]) : β (aeval t p e) (aeval t r e) = symbolEval (symbolOf β t e) (p * r) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, add_apply, map_add,
      LinearMap.add_apply, h₁, h₂, add_mul, map_add]
  | monomial n a =>
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => rw [map_add, add_apply, map_add, h₁, h₂, mul_add,
        map_add]
    | monomial m b =>
      rw [monomial_mul_monomial, symbolEval_monomial, aeval_monomial, aeval_monomial,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc, one_mul, smul_apply, smul_apply,
        map_smul, map_smul, LinearMap.smul_apply, hβ.apply_pow_pow_eq_symbol, smul_eq_mul,
        smul_eq_mul]
      ring

/-- **Lemma 2.3(c)** for the Hankel form with symbol `ψ`: `β(p(t)e, r(t)e) = ψ(pr)`, where `ψ` is
extended by `ψ_m = 0` for `m ≥ d`. -/
theorem hankelForm_apply_aeval_aeval (hb : IsBlock t e d) (ψ : ℕ → ℂ) (p r : ℂ[X]) :
    hankelForm hb ψ (aeval t p e) (aeval t r e) = symbolEval (truncSymbol d ψ) (p * r) := by
  rw [(hankelForm_isBalanced hb ψ).apply_aeval_aeval, symbolOf_hankelForm]

/-- Conversely (Lemma 2.3(a) and (b) together): every form balanced for `t` on a block is the
Hankel form with its own symbol. -/
theorem IsBalanced.eq_hankelForm {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t)
    (hb : IsBlock t e d) : β = hankelForm hb (symbolOf β t e) := by
  refine LinearMap.ext_basis hb.powBasis hb.powBasis fun i j => ?_
  rw [hb.powBasis_apply, hb.powBasis_apply, hβ.apply_pow_pow_eq_symbol, hankelForm_apply_pow]
  by_cases h : (i : ℕ) + j < d
  · rw [truncSymbol_of_lt _ h]
  · rw [truncSymbol_of_le _ (not_lt.1 h), IsBalanced.symbolOf_eq_zero hb (not_lt.1 h)]

end Hankel

end InvSubset
