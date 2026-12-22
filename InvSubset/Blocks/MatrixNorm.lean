import Statement

/-!
# Norms of bilinear forms and their matrices; the Schur test (paper Lemma 2.4)

Paper labels: `lem:matrix` (Lemma 2.4), `sec:forms` (Section 2),
 "Hankel forms on blocks" (Section 2.1).

Paper (`inverse_hyp.tex`), Sections 2 and 2.1:

> A bilinear form `β` […] is *continuous* if it is jointly continuous; on a normed space this means
> that `‖β‖ = sup{|β(x,y)| : ‖x‖ ≤ 1, ‖y‖ ≤ 1} < ∞`, and we then also say that `β` is *bounded*.
>
> **Lemma 2.4.** Let `E` be a Hilbert space with a finite orthonormal basis `(φ_k)_{k∈I}`, and let
> `β` be a bilinear form on `E` with matrix `B = (β(φ_k, φ_l))_{k,l∈I}`.
> (a) `‖β‖ = ‖B‖`, the operator norm of `B` on `ℓ²(I)`.
> (b) If `|B_{kl}| ≤ M` for all `k, l`, and every row and every column of `B` has at most `N`
>     nonzero entries, then `‖B‖ ≤ NM`.
> (c) Let `(h_a)_{a∈I'}` be a basis of `E` with `|β(h_a, h_b)| ≤ χ̄` for all `a, b`, and expand
>     `φ_k = Σ_a w_{ka} h_a`. Then `|B_{kl}| ≤ ‖w_k‖₁ ‖w_l‖₁ χ̄`, where `‖w_k‖₁ = Σ_a |w_{ka}|`.

Letters: the paper's indices `k, l` of the orthonormal basis are `p, q` in Lean and in the comments
below.

Lean names.
* `formNorm β` (for `E` finite-dimensional): the norm of `β` as a continuous bilinear map, i.e. the
  paper's `‖β‖`. `norm_apply_le_formNorm`, `formNorm_le_iff` (`‖β‖ ≤ M ⇔ |β(x,y)| ≤ M‖x‖‖y‖`),
  `formNorm_add_le`, `formNorm_smul`, `formNorm_le_of_bound`.
* `formMatrix φ β`, `apply_eq_sum_formMatrix`.
* (a): `formNorm_eq_norm_toEuclideanCLM` (`‖B‖` is `‖Matrix.toEuclideanCLM B‖`).
* (b): `schur_test` (the general Schur test, `‖B‖ ≤ √(RC)` from row sums `≤ R` and column sums
  `≤ C`), `norm_toEuclideanCLM_le_card_mul` (the paper's statement), and the form versions
  `formNorm_le_sqrt_of_sums`, `formNorm_le_card_mul`.
* (c): `norm_apply_sum_sum_le` (for any finite family `h`, not necessarily a basis, and any
  expansion coefficients) and `norm_formMatrix_le_of_basis` (the paper's statement).

Deviations: `DEVIATIONS.md`, R8.
-/

open Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

/-! ### The norm of a bilinear form on a finite-dimensional space -/

section FormNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A bilinear form on a finite-dimensional normed space, as a continuous bilinear map. -/
def toCLM₂ (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : E →L[ℂ] E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (E →L[ℂ] ℂ)).toLinearMap ∘ₗ β)

@[simp] theorem toCLM₂_apply (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y : E) : toCLM₂ β x y = β x y := rfl

/-- The paper's `‖β‖ = sup{|β(x,y)| : ‖x‖ ≤ 1, ‖y‖ ≤ 1}`. -/
def formNorm (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : ℝ := ‖toCLM₂ β‖

theorem formNorm_nonneg (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : 0 ≤ formNorm β := norm_nonneg (toCLM₂ β)

theorem norm_apply_le_formNorm (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    ‖β x y‖ ≤ formNorm β * ‖x‖ * ‖y‖ :=
  (toCLM₂ β).le_opNorm₂ x y

theorem formNorm_le_of_bound (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y, ‖β x y‖ ≤ M * ‖x‖ * ‖y‖) : formNorm β ≤ M :=
  (toCLM₂ β).opNorm_le_bound₂ hM h

theorem formNorm_le_iff (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M) :
    formNorm β ≤ M ↔ ∀ x y, ‖β x y‖ ≤ M * ‖x‖ * ‖y‖ :=
  ⟨fun h x y => (norm_apply_le_formNorm β x y).trans (by gcongr),
    formNorm_le_of_bound β hM⟩

theorem formNorm_add_le (β γ : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : formNorm (β + γ) ≤ formNorm β + formNorm γ :=
  formNorm_le_of_bound _ (add_nonneg (formNorm_nonneg _) (formNorm_nonneg _)) fun x y => by
    rw [LinearMap.add_apply, LinearMap.add_apply, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (norm_apply_le_formNorm _ _ _)
      (norm_apply_le_formNorm _ _ _))

theorem formNorm_smul_le (c : ℂ) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) :
    formNorm (c • β) ≤ ‖c‖ * formNorm β :=
  formNorm_le_of_bound _ (mul_nonneg (norm_nonneg _) (formNorm_nonneg _)) fun x y => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (norm_apply_le_formNorm β x y) (norm_nonneg c)).trans_eq
      (by ring)

theorem formNorm_zero : formNorm (0 : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) = 0 :=
  le_antisymm (formNorm_le_of_bound _ le_rfl fun x y => by simp) (formNorm_nonneg _)

end FormNorm

/-! ### Matrices in an orthonormal basis; Lemma 2.4(a) -/

section Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The matrix `B_{pq} = β(φ_p, φ_q)` of a bilinear form in an orthonormal basis. -/
def formMatrix (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) : Matrix I I ℂ :=
  Matrix.of fun p q => β (φ p) (φ q)

omit [FiniteDimensional ℂ E] [DecidableEq I] in
@[simp] theorem formMatrix_apply (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (p q : I) :
    formMatrix φ β p q = β (φ p) (φ q) := rfl

omit [FiniteDimensional ℂ E] [DecidableEq I] in
/-- `β(x, y) = Σ_{p,q} B_{pq} x_p y_q` in the coordinates `x_p = ⟪φ_p, x⟫`. -/
theorem apply_eq_sum_formMatrix (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y : E) :
    β x y = ∑ p, ∑ q, φ.repr x p * φ.repr y q * formMatrix φ β p q := by
  conv_lhs => rw [← φ.sum_repr x, ← φ.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    formMatrix_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem toEuclideanCLM_apply_apply (B : Matrix I I ℂ) (u : EuclideanSpace ℂ I) (p : I) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) B u) p = ∑ q, B p q * u q := by
  rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.ofLp_toLpLin]
  simp [Matrix.mulVec, dotProduct]

/-- The coordinatewise complex conjugate of a vector of `ℓ²(I)`. -/
def conjVec (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun p => conj (v p)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem conjVec_apply (v : EuclideanSpace ℂ I) (p : I) : conjVec v p = conj (v p) := rfl

omit [DecidableEq I] in
@[simp] theorem norm_conjVec (v : EuclideanSpace ℂ I) : ‖conjVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp

omit [FiniteDimensional ℂ E] in
/-- `β(x, y) = Σ_p x_p (B y)_p`. -/
theorem apply_eq_sum_toEuclideanCLM (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (x y : E) :
    β x y = ∑ p, φ.repr x p * (Matrix.toEuclideanCLM (𝕜 := ℂ) (formMatrix φ β) (φ.repr y)) p := by
  rw [apply_eq_sum_formMatrix φ β x y]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [toEuclideanCLM_apply_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- **Lemma 2.4(a)**: `‖β‖ = ‖B‖`, where `‖B‖` is the operator norm of `B` on `ℓ²(I)`. -/
theorem formNorm_eq_norm_toEuclideanCLM (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) :
    formNorm β = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (formMatrix φ β)‖ := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (formMatrix φ β)
  refine le_antisymm (formNorm_le_of_bound β (norm_nonneg A) fun x y => ?_) ?_
  · -- `β(x,y) = ⟪x̄, B y⟫` in coordinates
    have h : β x y = ⟪conjVec (φ.repr x), A (φ.repr y)⟫_ℂ := by
      rw [apply_eq_sum_toEuclideanCLM φ β x y, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [RCLike.inner_apply, conjVec_apply, RCLike.conj_conj]
      ring
    rw [h]
    calc ‖⟪conjVec (φ.repr x), A (φ.repr y)⟫_ℂ‖
        ≤ ‖conjVec (φ.repr x)‖ * ‖A (φ.repr y)‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖y‖) := by
          rw [norm_conjVec, LinearIsometryEquiv.norm_map]
          gcongr
          exact (A.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
      _ = ‖A‖ * ‖x‖ * ‖y‖ := by ring
  · refine A.opNorm_le_bound (formNorm_nonneg β) fun u => ?_
    set w := A u
    set x := φ.repr.symm (conjVec w)
    set y := φ.repr.symm u
    have hxy : β x y = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [apply_eq_sum_toEuclideanCLM φ β x y]
      simp only [x, y, LinearIsometryEquiv.apply_symm_apply, conjVec_apply]
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hb := norm_apply_le_formNorm β x y
    rw [hxy, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map, norm_conjVec] at hb
    rcases (norm_nonneg w).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (formNorm_nonneg β) (norm_nonneg u)
    · nlinarith

/-! ### Lemma 2.4(b): the Schur test -/

/-- **The Schur test** (Lemma 2.4(b), general form): if every row sum `Σ_q |B_{pq}|` is at most `R`
and every column sum `Σ_p |B_{pq}|` is at most `C`, then `‖B‖ ≤ √(RC)`. -/
theorem schur_test (B : Matrix I I ℂ) {R C : ℝ} (hR : ∀ p, ∑ q, ‖B p q‖ ≤ R)
    (hC : ∀ q, ∑ p, ‖B p q‖ ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ Real.sqrt (R * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  rcases isEmpty_or_nonempty I with hI | ⟨⟨p₀⟩⟩
  · have : (Matrix.toEuclideanCLM (𝕜 := ℂ) B) u = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hR0 : 0 ≤ R := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hR p₀)
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hC p₀)
  -- the square of the claim
  have key : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B u‖ ^ 2 ≤ R * C * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    -- row-wise Cauchy–Schwarz
    have row : ∀ p, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B u p‖ ^ 2 ≤
        R * ∑ q, ‖B p q‖ * ‖u q‖ ^ 2 := by
      intro p
      rw [toEuclideanCLM_apply_apply]
      have h1 : ‖∑ q, B p q * u q‖ ≤ ∑ q, Real.sqrt ‖B p q‖ * (Real.sqrt ‖B p q‖ * ‖u q‖) := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
        rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => Real.sqrt ‖B p q‖)
        (fun q => Real.sqrt ‖B p q‖ * ‖u q‖)
      simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
      calc ‖∑ q, B p q * u q‖ ^ 2
          ≤ (∑ q, Real.sqrt ‖B p q‖ * (Real.sqrt ‖B p q‖ * ‖u q‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ q, ‖B p q‖) * ∑ q, ‖B p q‖ * ‖u q‖ ^ 2 := h2
        _ ≤ R * ∑ q, ‖B p q‖ * ‖u q‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hR p)
              (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    calc ∑ p, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B u p‖ ^ 2
        ≤ ∑ p, R * ∑ q, ‖B p q‖ * ‖u q‖ ^ 2 := Finset.sum_le_sum fun p _ => row p
      _ = R * ∑ q, (∑ p, ‖B p q‖) * ‖u q‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ R * ∑ q, C * ‖u q‖ ^ 2 := by
          gcongr with q
          exact hC q
      _ = R * C * ∑ q, ‖u q‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
  have hrhs : Real.sqrt (R * C) * ‖u‖ = Real.sqrt (R * C * ‖u‖ ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hR0 hC0), Real.sqrt_sq (norm_nonneg _)]
  rw [hrhs]
  exact Real.le_sqrt_of_sq_le key

/-- Row and column sums from an entry bound and a count of nonzero entries. -/
theorem sum_norm_le_card_mul {J : Type*} [Fintype J] (f : J → ℂ) {N : ℕ} {M : ℝ}
    (hM : ∀ j, ‖f j‖ ≤ M) (hN : (Finset.univ.filter fun j => f j ≠ 0).card ≤ N) (hM0 : 0 ≤ M) :
    ∑ j, ‖f j‖ ≤ N * M := by
  rw [← Finset.sum_filter_of_ne (p := fun j => f j ≠ 0) fun j _ h => norm_ne_zero_iff.1 h]
  calc ∑ j ∈ Finset.univ.filter (fun j => f j ≠ 0), ‖f j‖
      ≤ (Finset.univ.filter fun j => f j ≠ 0).card • M := Finset.sum_le_card_nsmul _ _ _
          fun j _ => hM j
    _ ≤ N * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hM0

/-- **Lemma 2.4(b)**: if `|B_{pq}| ≤ M` and every row and every column of `B` has at most `N`
nonzero entries, then `‖B‖ ≤ NM`. -/
theorem norm_toEuclideanCLM_le_card_mul (B : Matrix I I ℂ) {N : ℕ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p q, ‖B p q‖ ≤ M)
    (hrow : ∀ p, (Finset.univ.filter fun q => B p q ≠ 0).card ≤ N)
    (hcol : ∀ q, (Finset.univ.filter fun p => B p q ≠ 0).card ≤ N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ N * M := by
  have h := schur_test B (R := N * M) (C := N * M)
    (fun p => sum_norm_le_card_mul _ (hM p) (hrow p) hM0)
    (fun q => sum_norm_le_card_mul (fun p => B p q) (fun p => hM p q) (hcol q) hM0)
  rwa [Real.sqrt_mul_self (mul_nonneg (Nat.cast_nonneg _) hM0)] at h

/-- Lemma 2.4(a)+(b) for forms: the Schur test with row sums `≤ R` and column sums `≤ C`. -/
theorem formNorm_le_sqrt_of_sums (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    {R C : ℝ} (hR : ∀ p, ∑ q, ‖β (φ p) (φ q)‖ ≤ R) (hC : ∀ q, ∑ p, ‖β (φ p) (φ q)‖ ≤ C) :
    formNorm β ≤ Real.sqrt (R * C) := by
  rw [formNorm_eq_norm_toEuclideanCLM φ]
  exact schur_test _ hR hC

/-- Lemma 2.4(a)+(b) for forms: `‖β‖ ≤ NM`. -/
theorem formNorm_le_card_mul (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {N : ℕ}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ p q, ‖β (φ p) (φ q)‖ ≤ M)
    (hrow : ∀ p, (Finset.univ.filter fun q => β (φ p) (φ q) ≠ 0).card ≤ N)
    (hcol : ∀ q, (Finset.univ.filter fun p => β (φ p) (φ q) ≠ 0).card ≤ N) :
    formNorm β ≤ N * M := by
  rw [formNorm_eq_norm_toEuclideanCLM φ]
  exact norm_toEuclideanCLM_le_card_mul _ hM0 hM hrow hcol

end Matrix

/-! ### Lemma 2.4(c): entries from an expansion -/

section Expansion

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]

/-- **Lemma 2.4(c)**, general form: if `|β(h_a, h_b)| ≤ χ̄` for all `a, b`, then
`|β(Σ_a u_a h_a, Σ_b v_b h_b)| ≤ ‖u‖₁ ‖v‖₁ χ̄`. (No basis property of `h` is needed.) -/
theorem norm_apply_sum_sum_le (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (h : ι → V) {χ : ℝ}
    (hχ : ∀ a b, ‖β (h a) (h b)‖ ≤ χ) (u v : ι → ℂ) :
    ‖β (∑ a, u a • h a) (∑ b, v b • h b)‖ ≤ (∑ a, ‖u a‖) * (∑ b, ‖v b‖) * χ := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc ‖∑ b, v b * ∑ a, u a * β (h a) (h b)‖
      ≤ ∑ b, ∑ a, ‖v b‖ * ‖u a‖ * χ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hχ a b) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ a, ‖u a‖) * (∑ b, ‖v b‖) * χ := by
        rw [mul_comm (∑ a, ‖u a‖), Finset.sum_mul_sum, Finset.sum_mul]
        simp only [Finset.sum_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Type*} [Fintype I] [DecidableEq I]

omit [FiniteDimensional ℂ E] [DecidableEq I] in
/-- **Lemma 2.4(c)**: with `φ_p = Σ_a w_{pa} h_a` for a basis `(h_a)`,
`|B_{pq}| ≤ ‖w_p‖₁ ‖w_q‖₁ χ̄`. -/
theorem norm_formMatrix_le_of_basis (φ : OrthonormalBasis I ℂ E) (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)
    (h : Basis ι ℂ E) {χ : ℝ} (hχ : ∀ a b, ‖β (h a) (h b)‖ ≤ χ) (p q : I) :
    ‖formMatrix φ β p q‖ ≤
      (∑ a, ‖h.repr (φ p) a‖) * (∑ b, ‖h.repr (φ q) b‖) * χ := by
  rw [formMatrix_apply]
  conv_lhs => rw [← h.sum_repr (φ p), ← h.sum_repr (φ q)]
  exact norm_apply_sum_sum_le β h hχ _ _

end Expansion

end InvSubset
