import InvSubset.IH.Nilpotent.NZeta
import InvSubset.Gadget.Poly

/-!
# The model is replaced by a nilpotent operator (paper Proposition 6.7)

Paper labels: `prop:cv-nilpotent` (Proposition 6.7), `eq:cv-sumform` (6.22), `eq:cv-gamma0` (6.23),
 `eq:cv-diag` (6.24), `eq:cv-approx` (6.25), `eq:cv-3gamma0` (6.26), `lem:cv-Nzeta` (Lemma 6.6),
 `subsec:cv-nilpotent` (Section 6.4).

Paper (`sec_conversion.tex`), Section 6.4:

> If `β'` and `β''` are bilinear forms on Hilbert spaces `E'` and `E''`, we write `β' ⊕ β''` for the
> form `(x_1 ⊕ x_2, x'_1 ⊕ x'_2) ↦ β'(x_1, x'_1) + β''(x_2, x'_2)` on `E' ⊕ E''`. Then
> (6.22)  `‖β' ⊕ β''‖ = max{‖β'‖, ‖β''‖}` […].
>
> **Proposition 6.7.** Let `S_0` be an operator on a finite-dimensional Hilbert space `E_0` which is
> diagonalizable with `L = dim E_0` distinct eigenvalues `ζ_1, …, ζ_L`, all in the disc
> `{ζ : |ζ-1| < 1/2}`, and let `v_1, …, v_L` be unit vectors with `S_0 v_k = ζ_k v_k`. Let `β̂` be a
> bilinear form on `E_0` which is balanced for `S_0`, let `c ≥ 1` be an integer and `γ > 0`. Let
> `X : ℂ^L → E_0` be the linear map which sends the `k`-th standard basis vector to `v_k`; it is
> invertible, because `v_1, …, v_L` is a basis of `E_0`. Let `cond(X) = ‖X‖ ‖X⁻¹‖`, and let
> (6.23)  `γ_0 = γ/(3 max{cond(X), c(3/2)^{c-1}})`,  `N ≥ 2` an integer with `(15/4)N^{-1/2} ≤ γ_0`.
> Then there are a Hilbert space `G°` of dimension `L(N-1)`, an operator `Y` and a bilinear form
> `β°` on `G°`, and a nilpotent operator `Q` on `E_0 ⊕ G°`, such that:
> (i) `‖Q - S_0 ⊕ Y‖ ≤ γ`.
> (ii) `‖Y‖ ≤ 1 + max_k |ζ_k - 1|` and `‖f(Y)^c‖ ≤ max_k |f(ζ_k)|^c + γ`.
> (iii) `β̂ ⊕ β°` is balanced for `Q`, and `‖β̂ ⊕ β°‖ = ‖β̂‖`.
> (iv) `Q^N = 0`, and `Q^{N-1}x ≠ 0` for every nonzero vector `x ∈ E_0`.

**Lean.** `E_0 ⊕ G°` is `WithLp 2 (E₀ × G)`, and `x ∈ E_0` is there the vector `toLp 2 (x, 0)`.
* `exists_nilpotent_replacement` is Proposition 6.7. The map `X` is an argument;
  `exists_eigenEquiv` constructs it from `S_0`, the `ζ_k` and the `v_k` if `L = dim E_0`.
  `gammaZero γ c X` is `γ_0`, and `exists_nat_le_gammaZero` gives an `N` as in (6.23), as large
  as one likes.
* For the conversion step, `thm:conversion-form` (Theorem 6.8): `sumOp A B` is `A ⊕ B`, with
  `aeval_sumOp` (`p(A ⊕ B) = p(A) ⊕ p(B)`),
  `norm_sumOp_le`, `adjoint_sumOp`; `sumForm β γ` is `β ⊕ γ`, with (6.22) as `formNorm_sumForm`.
* `G° = ⊕_k y_k^⊥` is `Gcirc y`, a finite `ℓ²`-sum of subspaces of `ℂ^N`, so it is in `Type`.
  `compr y T` is the compression of `T` to `y^⊥`, and `cutOp y λ T` is `λ ⊕ compr y T` on
  `ℂy ⊕ y^⊥`. The lemma on compressions is `norm_sub_cutOp_le`, which is (6.26).
* `glueTo y A` is `A ⊕ I : ℂ^L ⊕ G° → E_0 ⊕ G°`, on `G = ⊕_k ℂ^N`, and `glueFrom y B` is
  `B ⊕ I` in the other direction. So `X̃ = glueTo y X` and `X̃⁻¹ = glueFrom y X⁻¹`.

Differences from the paper: `DEVIATIONS.md`, IH7.4 to IH7.6.
-/

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

/-! ### Powers and polynomials of operators -/

section Powers

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- If `DA = BD`, then `D p(A) = p(B) D` for every polynomial `p`. -/
theorem comp_aeval_eq {A : H →L[ℂ] H} {B : H' →L[ℂ] H'} {D : H →L[ℂ] H'}
    (h : D ∘L A = B ∘L D) (p : ℂ[X]) : D ∘L aeval A p = aeval B p ∘L D := by
  have hp (n : ℕ) : D ∘L (A ^ n) = (B ^ n) ∘L D := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_def, mul_def, ← ContinuousLinearMap.comp_assoc, ih,
        ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, comp_add, ContinuousLinearMap.add_comp, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul, comp_smul,
      ContinuousLinearMap.smul_comp, hp]

/-- `‖A^j - B^j‖ ≤ j r^{j-1} ‖A - B‖` if `‖A‖, ‖B‖ ≤ r`. -/
theorem norm_pow_sub_pow_le {A B : H →L[ℂ] H} {r : ℝ} (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (j : ℕ) :
    ‖A ^ j - B ^ j‖ ≤ j * r ^ (j - 1) * ‖A - B‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hA
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : A ^ (j + 1) - B ^ (j + 1) = A ^ j * (A - B) + (A ^ j - B ^ j) * B := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have hAj : ‖A ^ j‖ ≤ r ^ j := by
      cases j with
      | zero => rw [pow_zero, pow_zero]; exact norm_id_le
      | succ j => exact (norm_pow_le' A j.succ_pos).trans (by gcongr)
    have h2 : (j : ℝ) * r ^ (j - 1) * r = j * r ^ j := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h1, Nat.add_sub_cancel]
    calc ‖A ^ j * (A - B) + (A ^ j - B ^ j) * B‖
        ≤ r ^ j * ‖A - B‖ + j * r ^ (j - 1) * ‖A - B‖ * r := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (norm_mul_le _ _).trans (by gcongr)
          · exact (norm_mul_le _ _).trans
              (mul_le_mul ih hB (norm_nonneg _) ((norm_nonneg _).trans ih))
      _ = r ^ j * ‖A - B‖ + (j * r ^ (j - 1) * r) * ‖A - B‖ := by ring
      _ = _ := by rw [h2]; push_cast; ring

/-- `‖p(A) - p(B)‖ ≤ |p|₁ c r^{c-1} ‖A - B‖` if `deg p ≤ c`, `r ≥ 1` and `‖A‖, ‖B‖ ≤ r`. -/
theorem norm_aeval_sub_aeval_le {A B : H →L[ℂ] H} {r : ℝ} (hr : 1 ≤ r) (hA : ‖A‖ ≤ r)
    (hB : ‖B‖ ≤ r) {p : ℂ[X]} {c : ℕ} (hp : p.natDegree ≤ c) :
    ‖aeval A p - aeval B p‖ ≤ l1 p * (c * r ^ (c - 1) * ‖A - B‖) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), aeval_eq_sum_range' (Nat.lt_succ_of_le hp),
    ← Finset.sum_sub_distrib, Gadget.l1_eq_sum_range_of_lt p (Nat.lt_succ_of_le hp),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : j ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [← smul_sub, norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_pow_sub_pow_le hA hB j).trans ?_) (norm_nonneg _)
  gcongr

end Powers

/-! ### Orthogonal sums of two spaces -/

section Sum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The operator `A ⊕ B` on the Hilbert space `E ⊕ F`. -/
def sumOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm : (E × F) →L[ℂ] WithLp 2 (E × F)) ∘L
    (A.prodMap B) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F : WithLp 2 (E × F) →L[ℂ] E × F)

theorem sumOp_apply (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : WithLp 2 (E × F)) :
    sumOp A B z = WithLp.toLp 2 (A z.fst, B z.snd) := rfl

/-- `p(A ⊕ B) = p(A) ⊕ p(B)`. -/
theorem aeval_sumOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) (p : ℂ[X]) :
    aeval (sumOp A B) p = sumOp (aeval A p) (aeval B p) := by
  have h1 := comp_aeval_eq (A := sumOp A B) (B := A) (D := WithLp.fstL 2 ℂ E F) rfl p
  have h2 := comp_aeval_eq (A := sumOp A B) (B := B) (D := WithLp.sndL 2 ℂ E F) rfl p
  refine ContinuousLinearMap.ext fun z => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact congrArg (fun T : WithLp 2 (E × F) →L[ℂ] E => T z) h1
  · exact congrArg (fun T : WithLp 2 (E × F) →L[ℂ] F => T z) h2

theorem norm_sumOp_le {A : E →L[ℂ] E} {B : F →L[ℂ] F} {M : ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ‖sumOp A B‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine opNorm_le_bound _ hM fun z => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 z, mul_add,
    ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_of_opNorm_le hA _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (B.le_of_opNorm_le hB _) 2)

/-- `(A ⊕ B)^* = A^* ⊕ B^*`. -/
theorem adjoint_sumOp [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    adjoint (sumOp A B) = sumOp (adjoint A) (adjoint B) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪adjoint A x.fst, y.fst⟫_ℂ + ⟪adjoint B x.snd, y.snd⟫_ℂ =
    ⟪x.fst, A y.fst⟫_ℂ + ⟪x.snd, B y.snd⟫_ℂ
  rw [adjoint_inner_left, adjoint_inner_left]

/-- The form `β' ⊕ β''` on `E ⊕ F`. -/
def sumForm (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (γ : F →ₗ[ℂ] F →ₗ[ℂ] ℂ) :
    WithLp 2 (E × F) →ₗ[ℂ] WithLp 2 (E × F) →ₗ[ℂ] ℂ :=
  β.compl₁₂ (WithLp.fstₗ 2 ℂ E F) (WithLp.fstₗ 2 ℂ E F) +
    γ.compl₁₂ (WithLp.sndₗ 2 ℂ E F) (WithLp.sndₗ 2 ℂ E F)

theorem sumForm_apply (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (γ : F →ₗ[ℂ] F →ₗ[ℂ] ℂ) (x x' : WithLp 2 (E × F)) :
    sumForm β γ x x' = β x.fst x'.fst + γ x.snd x'.snd := rfl

/-- **(6.22)**: `‖β' ⊕ β''‖ = max{‖β'‖, ‖β''‖}`. -/
theorem formNorm_sumForm [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (β : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (γ : F →ₗ[ℂ] F →ₗ[ℂ] ℂ) :
    formNorm (sumForm β γ) = max (formNorm β) (formNorm γ) := by
  have hM : 0 ≤ max (formNorm β) (formNorm γ) := (formNorm_nonneg β).trans (le_max_left _ _)
  refine le_antisymm (formNorm_le_of_bound _ hM fun x x' => ?_) (max_le ?_ ?_)
  · rw [sumForm_apply]
    have h1 := norm_apply_le_formNorm β x.fst x'.fst
    have h2 := norm_apply_le_formNorm γ x.snd x'.snd
    have hx := WithLp.prod_norm_sq_eq_of_L2 x
    have hx' := WithLp.prod_norm_sq_eq_of_L2 x'
    have h3 : ‖x.fst‖ * ‖x'.fst‖ + ‖x.snd‖ * ‖x'.snd‖ ≤ ‖x‖ * ‖x'‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, hx, hx']
      nlinarith [sq_nonneg (‖x.fst‖ * ‖x'.snd‖ - ‖x.snd‖ * ‖x'.fst‖)]
    calc ‖β x.fst x'.fst + γ x.snd x'.snd‖
        ≤ max (formNorm β) (formNorm γ) * ‖x.fst‖ * ‖x'.fst‖ +
            max (formNorm β) (formNorm γ) * ‖x.snd‖ * ‖x'.snd‖ := by
          refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) (h2.trans ?_))
          · gcongr; exact le_max_left _ _
          · gcongr; exact le_max_right _ _
      _ = max (formNorm β) (formNorm γ) *
            (‖x.fst‖ * ‖x'.fst‖ + ‖x.snd‖ * ‖x'.snd‖) := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr
  · refine formNorm_le_of_bound _ (formNorm_nonneg _) fun x y => ?_
    have h := norm_apply_le_formNorm (sumForm β γ) (WithLp.toLp 2 (x, 0)) (WithLp.toLp 2 (y, 0))
    simpa [sumForm_apply] using h
  · refine formNorm_le_of_bound _ (formNorm_nonneg _) fun x y => ?_
    have h := norm_apply_le_formNorm (sumForm β γ) (WithLp.toLp 2 (0, x)) (WithLp.toLp 2 (0, y))
    simpa [sumForm_apply] using h

end Sum

/-! ### Orthogonal sums of finitely many spaces -/

section Pi

variable {L : ℕ}

theorem norm_le_of_forall_apply_le {G G' : Fin L → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedAddCommGroup (G' k)] {M : ℝ} (hM : 0 ≤ M) {x : PiLp 2 G} {y : PiLp 2 G'}
    (h : ∀ k, ‖y k‖ ≤ M * ‖x k‖) : ‖y‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h k) 2

variable {G : Fin L → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]

/-- The operator `⊕_k T_k` on the Hilbert space `⊕_k G_k`. -/
def piOp (T : ∀ k, G k →L[ℂ] G k) : PiLp 2 G →L[ℂ] PiLp 2 G :=
  ((PiLp.continuousLinearEquiv 2 ℂ G).symm : (∀ k, G k) →L[ℂ] PiLp 2 G) ∘L
    ContinuousLinearMap.piMap T ∘L (PiLp.continuousLinearEquiv 2 ℂ G : PiLp 2 G →L[ℂ] ∀ k, G k)

@[simp] theorem piOp_apply (T : ∀ k, G k →L[ℂ] G k) (x : PiLp 2 G) (k : Fin L) :
    piOp T x k = T k (x k) := rfl

theorem aeval_piOp_apply (T : ∀ k, G k →L[ℂ] G k) (p : ℂ[X]) (x : PiLp 2 G) (k : Fin L) :
    aeval (piOp T) p x k = aeval (T k) p (x k) :=
  congrArg (fun S : PiLp 2 G →L[ℂ] G k => S x)
    (comp_aeval_eq (A := piOp T) (B := T k) (D := PiLp.proj 2 G k) rfl p)

theorem piOp_pow_apply (T : ∀ k, G k →L[ℂ] G k) (n : ℕ) (x : PiLp 2 G) (k : Fin L) :
    (piOp T ^ n) x k = (T k ^ n) (x k) := by
  simpa using aeval_piOp_apply T (X ^ n) x k

theorem norm_le_of_piOp {S : PiLp 2 G →L[ℂ] PiLp 2 G} {T : ∀ k, G k →L[ℂ] G k} {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ x k, S x k = T k (x k)) (hT : ∀ k, ‖T k‖ ≤ M) : ‖S‖ ≤ M :=
  opNorm_le_bound _ hM fun x => norm_le_of_forall_apply_le hM fun k => by
    rw [hS]; exact (T k).le_of_opNorm_le (hT k) _

end Pi

/-! ### Compressions to the orthogonal complement of a unit vector -/

section Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The paper's `G° = y^⊥`. -/
abbrev perp (y : H) : Submodule ℂ H := (ℂ ∙ y)ᗮ

theorem inner_perp (y : H) (g : perp y) : ⟪y, (g : H)⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 g.2

/-- The orthogonal projection of `H` onto `y^⊥`. -/
def perpProj (y : H) : H →L[ℂ] perp y := (perp y).orthogonalProjectionOnto

theorem coe_perpProj {y : H} (hy : ‖y‖ = 1) (x : H) :
    (perpProj y x : H) = x - ⟪y, x⟫_ℂ • y := by
  have h := Submodule.starProjection_orthogonal_val (K := ℂ ∙ y) x
  rw [Submodule.starProjection_unit_singleton ℂ hy] at h
  exact h

theorem perpProj_coe {y : H} (g : perp y) : perpProj y (g : H) = g :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self g

theorem perpProj_self {y : H} (hy : ‖y‖ = 1) : perpProj y y = 0 := by
  apply Subtype.ext
  rw [coe_perpProj hy, inner_self_eq_norm_sq_to_K, hy]; simp

/-- `x = ⟨x,y⟩ y + x°`. -/
theorem eq_add_perpProj {y : H} (hy : ‖y‖ = 1) (x : H) :
    x = ⟪y, x⟫_ℂ • y + (perpProj y x : H) := by
  rw [coe_perpProj hy]; abel

theorem norm_sq_add_perp {y : H} (hy : ‖y‖ = 1) (a : ℂ) (g : perp y) :
    ‖a • y + (g : H)‖ ^ 2 = ‖a‖ ^ 2 + ‖g‖ ^ 2 := by
  have h : ⟪a • y, (g : H)⟫_ℂ = 0 := by rw [inner_smul_left, inner_perp, mul_zero]
  rw [@norm_add_sq ℂ, h, norm_smul, hy, mul_one]
  simp

theorem norm_sq_eq_perp {y : H} (hy : ‖y‖ = 1) (x : H) :
    ‖x‖ ^ 2 = ‖⟪y, x⟫_ℂ‖ ^ 2 + ‖perpProj y x‖ ^ 2 := by
  conv_lhs => rw [eq_add_perpProj hy x]
  exact norm_sq_add_perp hy _ _

/-- The compression of `T` to `y^⊥`. -/
def compr (y : H) (T : H →L[ℂ] H) : perp y →L[ℂ] perp y :=
  perpProj y ∘L T ∘L (perp y).subtypeL

theorem norm_compr_le (y : H) (T : H →L[ℂ] H) : ‖compr y T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  exact ((perp y).norm_orthogonalProjectionOnto_apply_le _).trans (T.le_opNorm (g : H))

/-- The operator `λ ⊕ Y` on `H = ℂy ⊕ y^⊥`, where `Y` is the compression of `T` to `y^⊥`. -/
def cutOp (y : H) (l : ℂ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  l • (innerSL ℂ y).smulRight y + (perp y).subtypeL ∘L compr y T ∘L perpProj y

theorem cutOp_apply (y : H) (l : ℂ) (T : H →L[ℂ] H) (x : H) :
    cutOp y l T x = (l * ⟪y, x⟫_ℂ) • y + (compr y T (perpProj y x) : H) := by
  rw [mul_smul]; rfl

theorem inner_cutOp {y : H} (hy : ‖y‖ = 1) (l : ℂ) (T : H →L[ℂ] H) (x : H) :
    ⟪y, cutOp y l T x⟫_ℂ = l * ⟪y, x⟫_ℂ := by
  rw [cutOp_apply, inner_add_right, inner_perp, inner_smul_right, inner_self_eq_norm_sq_to_K, hy]
  simp

theorem perpProj_cutOp {y : H} (hy : ‖y‖ = 1) (l : ℂ) (T : H →L[ℂ] H) (x : H) :
    perpProj y (cutOp y l T x) = compr y T (perpProj y x) := by
  rw [cutOp_apply, map_add, map_smul, perpProj_self hy, smul_zero, zero_add, perpProj_coe]

theorem norm_cutOp_le {y : H} (hy : ‖y‖ = 1) {l : ℂ} {T : H →L[ℂ] H} {M : ℝ} (hl : ‖l‖ ≤ M)
    (hT : ‖T‖ ≤ M) : ‖cutOp y l T‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hl
  refine opNorm_le_bound _ hM fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [cutOp_apply, norm_sq_add_perp hy, mul_pow, norm_sq_eq_perp hy x, mul_add, ← mul_pow,
    ← mul_pow, norm_mul]
  refine add_le_add ?_ (pow_le_pow_left₀ (norm_nonneg _)
    ((compr y T).le_of_opNorm_le ((norm_compr_le y T).trans hT) _) 2)
  gcongr

/-- **(6.26)**, for one operator `T` and a unit vector `y`: if `‖Ty - λy‖ ≤ g` and
`‖T^*y - \bar λ y‖ ≤ g`, then `‖T - (λ ⊕ Y)‖ ≤ 2g`. (The paper has the constant `3`.) -/
theorem norm_sub_cutOp_le [CompleteSpace H] {y : H} (hy : ‖y‖ = 1) {l : ℂ} {T : H →L[ℂ] H} {g : ℝ}
    (h1 : ‖T y - l • y‖ ≤ g) (h2 : ‖adjoint T y - conj l • y‖ ≤ g) :
    ‖T - cutOp y l T‖ ≤ 2 * g := by
  have hg : 0 ≤ g := (norm_nonneg _).trans h1
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  set a := ⟪y, x⟫_ℂ with ha
  set u := perpProj y x with hu
  have hx : x = a • y + (u : H) := eq_add_perpProj hy x
  have key : (T - cutOp y l T) x =
      a • (T y - l • y) + ⟪adjoint T y - conj l • y, (u : H)⟫_ℂ • y := by
    have h3 : ((compr y T u : perp y) : H) = T u - ⟪y, T u⟫_ℂ • y := coe_perpProj hy _
    have h4 : ⟪adjoint T y - conj l • y, (u : H)⟫_ℂ = ⟪y, T u⟫_ℂ := by
      rw [inner_sub_left, adjoint_inner_left, inner_smul_left, inner_perp, mul_zero, sub_zero]
    rw [sub_apply, cutOp_apply, ← ha, ← hu, h3, h4]
    nth_rewrite 1 [hx]
    rw [map_add, map_smul]
    module
  have hnx := norm_sq_eq_perp hy x
  have ha1 : ‖a‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hnx]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hu1 : ‖(u : H)‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hnx]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [key]
  calc _ ≤ ‖x‖ * g + g * ‖x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; gcongr
        · rw [norm_smul, hy, mul_one]
          exact (norm_inner_le_norm _ _).trans (by gcongr)
    _ = _ := by ring

/-- `p(Y)` is dominated by `p(λ ⊕ Y) = p(λ) ⊕ p(Y)`. -/
theorem norm_aeval_compr_le (y : H) (l : ℂ) (T : H →L[ℂ] H) (p : ℂ[X]) :
    ‖aeval (compr y T) p‖ ≤ ‖aeval (cutOp y l T) p‖ := by
  have h : (perp y).subtypeL ∘L compr y T = cutOp y l T ∘L (perp y).subtypeL := by
    ext g
    change ((compr y T g : perp y) : H) = cutOp y l T (g : H)
    rw [cutOp_apply, inner_perp, mul_zero, zero_smul, zero_add, perpProj_coe]
  refine opNorm_le_bound _ (norm_nonneg _) fun g => ?_
  have h1 : ((aeval (compr y T) p g : perp y) : H) = aeval (cutOp y l T) p (g : H) :=
    congrArg (fun S : perp y →L[ℂ] H => S g) (comp_aeval_eq h p)
  calc ‖aeval (compr y T) p g‖ = ‖aeval (cutOp y l T) p (g : H)‖ := by rw [← h1]; rfl
    _ ≤ _ := (aeval (cutOp y l T) p).le_opNorm (g : H)

theorem finrank_perp [FiniteDimensional ℂ H] {y : H} (hy : ‖y‖ = 1) :
    finrank ℂ (perp y) = finrank ℂ H - 1 := by
  have h1 := (ℂ ∙ y).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (by rintro rfl; simp at hy)] at h1
  unfold perp
  omega

end Compression

/-! ### The spaces `G = ℂ^L ⊕ G°` and `E₀ ⊕ G°` -/

section Glue

/-- `Aa = Σ_k a_k A u_k`. -/
theorem apply_eq_sum_single {L : ℕ} {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    (A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) (a : EuclideanSpace ℂ (Fin L)) :
    A a = ∑ k, a k • A (EuclideanSpace.single k 1) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

variable {L : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]

/-- The paper's `G° = ⊕_k y_k^⊥`. -/
abbrev Gcirc (y : Fin L → H) : Type _ := PiLp 2 fun k => perp (y k)

/-- The operator `A ⊕ I : ℂ^L ⊕ G° → E₀ ⊕ G°`, on `G = ⊕_k H = ℂ^L ⊕ G°`, where the unit vector
`y_k` of the `k`-th summand is the `k`-th standard basis vector of `ℂ^L`. For `A = X` this is the
paper's `X̃`. -/
def glueTo (y : Fin L → H) (A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) :
    PiLp 2 (fun _ : Fin L => H) →L[ℂ] WithLp 2 (E₀ × Gcirc y) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2
        (A (WithLp.toLp 2 fun k => ⟪y k, x k⟫_ℂ), WithLp.toLp 2 fun k => perpProj (y k) (x k))
      map_add' := fun x x' => by
        refine WithLp.ofLp_injective 2
          (Prod.ext ?_ (PiLp.ext fun k => map_add (perpProj (y k)) _ _))
        refine Eq.trans ?_ (map_add A _ _)
        exact congrArg A (PiLp.ext fun k => inner_add_right _ _ _)
      map_smul' := fun c x => by
        refine WithLp.ofLp_injective 2
          (Prod.ext ?_ (PiLp.ext fun k => map_smul (perpProj (y k)) _ _))
        refine Eq.trans ?_ (map_smul A _ _)
        exact congrArg A (PiLp.ext fun k => inner_smul_right _ _ _) }

/-- The operator `B ⊕ I : E₀ ⊕ G° → ℂ^L ⊕ G° = G`. For `B = X⁻¹` this is the paper's `X̃⁻¹`. -/
def glueFrom [FiniteDimensional ℂ E₀] (y : Fin L → H) (B : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)) :
    WithLp 2 (E₀ × Gcirc y) →L[ℂ] PiLp 2 (fun _ : Fin L => H) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun k => B z.fst k • y k + (z.snd k : H)
      map_add' := fun z z' => by
        ext k
        simp only [WithLp.add_fst, WithLp.add_snd, map_add, PiLp.add_apply, Submodule.coe_add]
        module
      map_smul' := fun c z => by
        ext k
        simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, PiLp.smul_apply,
          Submodule.coe_smul, RingHom.id_apply, smul_eq_mul]
        module }

variable {y : Fin L → H}

theorem glueTo_fst (A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) (x : PiLp 2 fun _ : Fin L => H) :
    (glueTo y A x).fst = A (WithLp.toLp 2 fun k => ⟪y k, x k⟫_ℂ) := rfl

theorem glueTo_snd_apply (A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) (x : PiLp 2 fun _ : Fin L => H)
    (k : Fin L) : (glueTo y A x).snd k = perpProj (y k) (x k) := rfl

variable [FiniteDimensional ℂ E₀]

theorem glueFrom_apply (B : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)) (z : WithLp 2 (E₀ × Gcirc y))
    (k : Fin L) : glueFrom y B z k = B z.fst k • y k + (z.snd k : H) := rfl

variable (hy : ∀ k, ‖y k‖ = 1)
include hy

theorem glueTo_glueFrom (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) (z : WithLp 2 (E₀ × Gcirc y)) :
    glueTo y (X : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀)
      (glueFrom y (X.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)) z) = z := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change X (WithLp.toLp 2 fun k => ⟪y k, X.symm z.fst k • y k + (z.snd k : H)⟫_ℂ) = z.fst
    rw [← X.eq_symm_apply]
    ext k
    change ⟪y k, X.symm z.fst k • y k + (z.snd k : H)⟫_ℂ = _
    rw [inner_add_right, inner_smul_right, inner_perp, inner_self_eq_norm_sq_to_K, hy]
    simp
  · change (WithLp.toLp 2 fun k => perpProj (y k) (X.symm z.fst k • y k + (z.snd k : H))) = z.snd
    refine PiLp.ext fun k => ?_
    change perpProj (y k) (X.symm z.fst k • y k + (z.snd k : H)) = z.snd k
    rw [map_add, map_smul, perpProj_self (hy k), smul_zero, zero_add, perpProj_coe]

theorem glueFrom_glueTo (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) (x : PiLp 2 fun _ : Fin L => H) :
    glueFrom y (X.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L))
      (glueTo y (X : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) x) = x := by
  refine PiLp.ext fun k => ?_
  rw [glueFrom_apply, glueTo_fst, glueTo_snd_apply]
  change (X.symm (X (WithLp.toLp 2 fun k => ⟪y k, x k⟫_ℂ))) k • y k + _ = _
  rw [X.symm_apply_apply]
  exact (eq_add_perpProj (hy k) (x k)).symm

omit [FiniteDimensional ℂ E₀] in
/-- `‖A ⊕ I‖ ≤ max{‖A‖, 1}`. -/
theorem norm_glueTo_le {A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀} {M : ℝ} (hA : ‖A‖ ≤ M)
    (hM : 1 ≤ M) : ‖glueTo y A‖ ≤ M := by
  refine opNorm_le_bound _ (by linarith) fun x => ?_
  apply le_of_sq_le_sq _ (by positivity)
  set a : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 fun k => ⟪y k, x k⟫_ℂ with ha
  have h1 : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖(glueTo y A x).snd‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => norm_sq_eq_perp (hy k) (x k)
  have h2 : ‖(glueTo y A x).fst‖ ^ 2 ≤ (M * ‖a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.le_of_opNorm_le hA a) 2
  have h3 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, h1]
  nlinarith [sq_nonneg ‖(glueTo y A x).snd‖]

/-- `‖B ⊕ I‖ ≤ max{‖B‖, 1}`. -/
theorem norm_glueFrom_le {B : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)} {M : ℝ} (hB : ‖B‖ ≤ M)
    (hM : 1 ≤ M) : ‖glueFrom y B‖ ≤ M := by
  refine opNorm_le_bound _ (by linarith) fun z => ?_
  apply le_of_sq_le_sq _ (by positivity)
  have h1 : ‖glueFrom y B z‖ ^ 2 = ‖B z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => norm_sq_add_perp (hy k) _ _
  have h2 : ‖B z.fst‖ ^ 2 ≤ (M * ‖z.fst‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (B.le_of_opNorm_le hB _) 2
  have h3 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  rw [h1, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [sq_nonneg ‖z.snd‖]

omit [FiniteDimensional ℂ E₀] in
/-- `X̃ (X⁻¹S₀X ⊕ Y) X̃⁻¹ = S₀ ⊕ Y`, in the form `X̃ (⊕_k (ζ_k ⊕ Y_k)) = (S₀ ⊕ Y) X̃`. -/
theorem glueTo_piOp_cutOp {A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀} {S₀ : E₀ →L[ℂ] E₀}
    {ζ : Fin L → ℂ}
    (hA : ∀ k, S₀ (A (EuclideanSpace.single k 1)) = ζ k • A (EuclideanSpace.single k 1))
    (T : Fin L → H →L[ℂ] H) (x : PiLp 2 fun _ : Fin L => H) :
    glueTo y A (piOp (fun k => cutOp (y k) (ζ k) (T k)) x) =
      sumOp S₀ (piOp fun k => compr (y k) (T k)) (glueTo y A x) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change A (WithLp.toLp 2 fun k => ⟪y k, cutOp (y k) (ζ k) (T k) (x k)⟫_ℂ) =
      S₀ (A (WithLp.toLp 2 fun k => ⟪y k, x k⟫_ℂ))
    simp only [inner_cutOp (hy _)]
    rw [apply_eq_sum_single A, apply_eq_sum_single A, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hA, smul_smul, mul_comm]
  · change (WithLp.toLp 2 fun k => perpProj (y k) (cutOp (y k) (ζ k) (T k) (x k))) =
      WithLp.toLp 2 fun k => compr (y k) (T k) (perpProj (y k) (x k))
    simp only [perpProj_cutOp (hy _)]

theorem finrank_Gcirc : finrank ℂ (Gcirc y) = L * (finrank ℂ H - 1) := by
  rw [(WithLp.linearEquiv 2 ℂ (∀ k, perp (y k))).finrank_eq, finrank_pi_fintype]
  simp [finrank_perp (hy _)]

end Glue

/-! ### Proposition 6.7 -/

section Replace

variable {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
  {L : ℕ} {S₀ : E₀ →L[ℂ] E₀} {ζ : Fin L → ℂ} {v : Fin L → E₀}

/-- **The map `X`** of Proposition 6.7: if `S₀` has `L = dim E₀` distinct eigenvalues `ζ_k` with
eigenvectors `v_k ≠ 0`, there is an invertible `X : ℂ^L → E₀` which sends the `k`-th standard basis
vector to `v_k`. -/
theorem exists_eigenEquiv (hL : finrank ℂ E₀ = L) [FiniteDimensional ℂ E₀]
    (hζ : Function.Injective ζ) (hv0 : ∀ k, v k ≠ 0) (hv : ∀ k, S₀ (v k) = ζ k • v k) :
    ∃ X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀, ∀ k, X (EuclideanSpace.single k 1) = v k := by
  have hli : LinearIndependent ℂ v :=
    End.eigenvectors_linearIndependent' (S₀ : E₀ →ₗ[ℂ] E₀) ζ hζ v fun k =>
      ⟨End.mem_eigenspace_iff.2 (hv k), hv0 k⟩
  rcases isEmpty_or_nonempty (Fin L) with h | h
  · have h1 : finrank ℂ (EuclideanSpace ℂ (Fin L)) = finrank ℂ E₀ := by
      rw [hL, finrank_euclideanSpace_fin]
    exact ⟨(LinearEquiv.ofFinrankEq _ _ h1).toContinuousLinearEquiv, fun k => h.elim k⟩
  · set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hL]) with hb
    refine ⟨((EuclideanSpace.basisFun (Fin L) ℂ).toBasis.equiv b
      (Equiv.refl _)).toContinuousLinearEquiv, fun k => ?_⟩
    have h1 : EuclideanSpace.single k (1 : ℂ) = (EuclideanSpace.basisFun (Fin L) ℂ).toBasis k := by
      simp
    rw [h1]
    refine (Basis.equiv_apply _ _ _ _).trans ?_
    simp [hb]

/-- **(6.24)**: `β̂(v_k, v_l) = 0` for `k ≠ l`. -/
theorem form_eigenvectors_eq_zero {β : E₀ →ₗ[ℂ] E₀ →ₗ[ℂ] ℂ} (hβ : IsBalanced β S₀)
    (hζ : Function.Injective ζ) (hv : ∀ k, S₀ (v k) = ζ k • v k) {k l : Fin L} (hkl : k ≠ l) :
    β (v k) (v l) = 0 := by
  have h := hβ (v k) (v l)
  rw [hv, hv, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← sub_eq_zero,
    ← sub_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hζ.ne hkl))

/-- The number `γ₀ = γ/(3 max{cond(X), c(3/2)^{c-1}})` of (6.23), `cond(X) = ‖X‖ ‖X⁻¹‖`. -/
def gammaZero (γ : ℝ) (c : ℕ) (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) : ℝ :=
  γ / (3 * max (‖(X : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀)‖ *
    ‖(X.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L))‖) (c * (3 / 2) ^ (c - 1)))

theorem gammaZero_max_pos {c : ℕ} (hc : 1 ≤ c) (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) :
    0 < max (‖(X : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀)‖ *
      ‖(X.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L))‖) ((c : ℝ) * (3 / 2) ^ (c - 1)) := by
  have : (0 : ℝ) < c := by exact_mod_cast hc
  exact lt_max_of_lt_right (by positivity)

theorem gammaZero_pos {γ : ℝ} (hγ : 0 < γ) {c : ℕ} (hc : 1 ≤ c)
    (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) : 0 < gammaZero γ c X :=
  div_pos hγ (mul_pos (by norm_num) (gammaZero_max_pos hc X))

/-- The integer `N` of (6.23) exists, and it may be taken as large as one likes. -/
theorem exists_nat_le_gammaZero {γ : ℝ} (hγ : 0 < γ) {c : ℕ} (hc : 1 ≤ c)
    (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ 2 ≤ N ∧ 15 / 4 * (√N)⁻¹ ≤ gammaZero γ c X := by
  have h0 := gammaZero_pos hγ hc X
  obtain ⟨n, hn⟩ := exists_nat_ge ((15 / 4 / gammaZero γ c X) ^ 2)
  refine ⟨max n (max N₀ 2), by omega, by omega, ?_⟩
  have h1 : 15 / 4 / gammaZero γ c X ≤ √(max n (max N₀ 2) : ℕ) :=
    Real.le_sqrt_of_sq_le (hn.trans (by exact_mod_cast le_max_left _ _))
  have h2 : 0 < 15 / 4 / gammaZero γ c X := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (h2.trans_le h1)]
  rwa [div_le_iff₀ h0, mul_comm] at h1

/-- The form `β_Ñ(x, x') = Σ_k d_k ⟨x_k, 𝒞x'_k⟩`, restricted to `G° = ⊕_k y_k^⊥`. -/
def betaCirc {N : ℕ} (y : Fin L → EuclideanSpace ℂ (Fin N)) (d : Fin L → ℂ) :
    Gcirc y →ₗ[ℂ] Gcirc y →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun g g' => ∑ k, d k * flipForm N (g k) (g' k))
    (fun x y z => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])
    (fun x y z => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

theorem betaCirc_apply {N : ℕ} (y : Fin L → EuclideanSpace ℂ (Fin N)) (d : Fin L → ℂ)
    (g g' : Gcirc y) :
    betaCirc y d g g' = ∑ k, d k * flipForm N (g k : EuclideanSpace ℂ (Fin N)) (g' k) := rfl

theorem formNorm_betaCirc_le {N : ℕ} (y : Fin L → EuclideanSpace ℂ (Fin N)) {d : Fin L → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ k, ‖d k‖ ≤ M) : formNorm (betaCirc y d) ≤ M := by
  refine formNorm_le_of_bound _ hM fun g g' => ?_
  have h1 : ∑ k, ‖g k‖ * ‖g' k‖ ≤ ‖g‖ * ‖g'‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [betaCirc_apply, mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 hM))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hd k) (norm_flipForm_apply_le _ _) (norm_nonneg _) hM

/-- `⟨x, 𝒞x'⟩ = aa' + ⟨g, 𝒞g'⟩` for `x = ay + g`, `x' = a'y + g'`, where `𝒞y = y`, `‖y‖ = 1` and
`g, g' ⊥ y`. -/
theorem flipForm_eq_add_perp {N : ℕ} {y : EuclideanSpace ℂ (Fin N)} (hy : ‖y‖ = 1)
    (hCy : flipC y = y) (x x' : EuclideanSpace ℂ (Fin N)) :
    flipForm N x x' = ⟪y, x⟫_ℂ * ⟪y, x'⟫_ℂ +
      flipForm N (perpProj y x : EuclideanSpace ℂ (Fin N)) (perpProj y x') := by
  have h1 (g : perp y) : flipForm N (g : EuclideanSpace ℂ (Fin N)) y = 0 := by
    rw [flipForm_eq_inner, hCy, inner_perp]
  have h2 (g : perp y) : flipForm N y (g : EuclideanSpace ℂ (Fin N)) = 0 := by
    rw [flipForm_comm, h1]
  have h3 : flipForm N y y = 1 := by
    rw [flipForm_eq_inner, hCy, inner_self_eq_norm_sq_to_K, hy]; simp
  conv_lhs => rw [eq_add_perpProj hy x, eq_add_perpProj hy x']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2, h3, smul_eq_mul]
  ring

/-- `β_Q = β̂ ⊕ β°`, in the form `(β̂ ⊕ β°)(X̃x, X̃x') = β_Ñ(x, x')`. -/
theorem sumForm_glueTo {N : ℕ} {y : Fin L → EuclideanSpace ℂ (Fin N)} (hy : ∀ k, ‖y k‖ = 1)
    (hCy : ∀ k, flipC (y k) = y k) {β : E₀ →ₗ[ℂ] E₀ →ₗ[ℂ] ℂ}
    (hvv : ∀ k l, k ≠ l → β (v k) (v l) = 0) {A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀}
    (hA : ∀ k, A (EuclideanSpace.single k 1) = v k)
    (x x' : PiLp 2 fun _ : Fin L => EuclideanSpace ℂ (Fin N)) :
    sumForm β (betaCirc y fun k => β (v k) (v k)) (glueTo y A x) (glueTo y A x') =
      ∑ k, β (v k) (v k) * flipForm N (x k) (x' k) := by
  have h1 (a a' : EuclideanSpace ℂ (Fin L)) :
      β (A a) (A a') = ∑ k, β (v k) (v k) * (a k * a' k) := by
    rw [apply_eq_sum_single A a, apply_eq_sum_single A a']
    simp only [hA, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · ring
    · intro l _ hl; rw [hvv l k hl]; ring
    · simp
  rw [sumForm_apply, glueTo_fst, glueTo_fst, h1, betaCirc_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flipForm_eq_add_perp (hy k) (hCy k) (x k), mul_add]
  rfl

/-- **Proposition 6.7.** `S₀` is an operator on `E₀` with eigenvalues `ζ_1, …, ζ_L`, distinct and
in the disc `|ζ - 1| < 1/2`, and unit eigenvectors `v_1, …, v_L`; `X : ℂ^L → E₀` is the invertible
map that sends the standard basis to `(v_k)` (it exists, by `exists_eigenEquiv`, if `L = dim E₀`);
`β̂` is balanced for `S₀`; `c ≥ 1`, `γ > 0`, and `N` is as in (6.23). Then there are a Hilbert space
`G°` of dimension `L(N-1)`, `Y` and `β°` on `G°`, and `Q` on `E₀ ⊕ G°` with (i)–(iv).
`f(Y)^c` is written `aeval Y (fPoly α ^ c)`. -/
theorem exists_nilpotent_replacement [FiniteDimensional ℂ E₀] {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hζ : Function.Injective ζ) (hζ1 : ∀ k, ‖ζ k - 1‖ < 1 / 2)
    (hv1 : ∀ k, ‖v k‖ = 1) (hv : ∀ k, S₀ (v k) = ζ k • v k)
    {β : E₀ →ₗ[ℂ] E₀ →ₗ[ℂ] ℂ} (hβ : IsBalanced β S₀) {c : ℕ} (hc : 1 ≤ c) {γ : ℝ} (hγ : 0 < γ)
    (X : EuclideanSpace ℂ (Fin L) ≃L[ℂ] E₀) (hX : ∀ k, X (EuclideanSpace.single k 1) = v k)
    {N : ℕ} (hN : 2 ≤ N) (hNγ : 15 / 4 * (√N)⁻¹ ≤ gammaZero γ c X) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G)
      (_ : FiniteDimensional ℂ G) (Y : G →L[ℂ] G) (βG : G →ₗ[ℂ] G →ₗ[ℂ] ℂ)
      (Q : WithLp 2 (E₀ × G) →L[ℂ] WithLp 2 (E₀ × G)),
      finrank ℂ G = L * (N - 1) ∧
      -- (i)
      ‖Q - sumOp S₀ Y‖ ≤ γ ∧
      -- (ii)
      ‖Y‖ ≤ 1 + ⨆ k, ‖ζ k - 1‖ ∧
      ‖aeval Y (fPoly α ^ c)‖ ≤ (⨆ k, ‖(fPoly α).eval (ζ k)‖ ^ c) + γ ∧
      -- (iii)
      IsBalanced (sumForm β βG) Q ∧
      formNorm (sumForm β βG) = formNorm β ∧
      -- (iv)
      Q ^ N = 0 ∧
      ∀ x : E₀, x ≠ 0 → (Q ^ (N - 1)) (WithLp.toLp 2 (x, 0)) ≠ 0 := by
  have hN1 : 1 ≤ N := by omega
  choose y hy hCy hy0 hyadj hyN using fun k =>
    exists_flat_vector (N := N) hα0 hα1 (hζ1 k) hN1
  set g₀ := gammaZero γ c X with hg₀
  have hg₀0 : 0 < g₀ := gammaZero_pos hγ hc X
  -- the operators `N_k`, `ζ_k ⊕ Y_k`, `Y_k`
  set T : Fin L → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    fun k => NZeta α (ζ k) N with hT
  set D := fun k => cutOp (y k) (ζ k) (T k) with hD
  have hTD (k) : ‖T k - D k‖ ≤ 2 * g₀ :=
    norm_sub_cutOp_le (hy k) ((hyN k).le.trans hNγ) (by
      rw [← hyadj k]; exact (hyN k).le.trans hNγ)
  have hTn (k) : ‖T k‖ ≤ 1 + ‖ζ k - 1‖ := norm_NZeta_le hα0 hα1 (hζ1 k)
  have hT32 (k) : ‖T k‖ ≤ 3 / 2 := (hTn k).trans (by linarith [hζ1 k])
  have hD32 (k) : ‖D k‖ ≤ 3 / 2 := by
    refine norm_cutOp_le (hy k) ?_ (hT32 k)
    have h1 := norm_add_le (ζ k - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith [hζ1 k]
  -- the constant `γ₀`
  set A : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀ :=
    (X : EuclideanSpace ℂ (Fin L) →L[ℂ] E₀) with hAdef
  set B : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L) :=
    (X.symm : E₀ →L[ℂ] EuclideanSpace ℂ (Fin L)) with hBdef
  set m := max (‖A‖ * ‖B‖) ((c : ℝ) * (3 / 2) ^ (c - 1)) with hm
  have hm0 : 0 < m := gammaZero_max_pos hc X
  have hg₀m : 3 * g₀ * m = γ := by
    rw [hg₀, gammaZero, ← hm]; field_simp
  have hA (k) : A (EuclideanSpace.single k 1) = v k := hX k
  have hAS (k) : S₀ (A (EuclideanSpace.single k 1)) = ζ k • A (EuclideanSpace.single k 1) := by
    rw [hA, hv]
  -- `Q = X̃ Ñ X̃⁻¹`
  set Nt := piOp T with hNt
  set Q := glueTo y A ∘L Nt ∘L glueFrom y B with hQ
  have hinv (x) : glueFrom y B (glueTo y A x) = x := glueFrom_glueTo hy X x
  have hinv' (z) : glueTo y A (glueFrom y B z) = z := glueTo_glueFrom hy X z
  have hQX : glueTo y A ∘L Nt = Q ∘L glueTo y A := by
    ext1 x; simp only [hQ, comp_apply, hinv]
  have hQpow (n : ℕ) (x) : (Q ^ n) (glueTo y A x) = glueTo y A ((Nt ^ n) x) := by
    have h := comp_aeval_eq hQX ((Polynomial.X : ℂ[X]) ^ n)
    simp only [map_pow, aeval_X] at h
    exact (congrArg (fun S : _ →L[ℂ] _ => S x) h).symm
  have hvv (k l : Fin L) (hkl : k ≠ l) : β (v k) (v l) = 0 :=
    form_eigenvectors_eq_zero hβ hζ hv hkl
  have hbdd1 : BddAbove (Set.range fun k => ‖ζ k - 1‖) := Set.finite_range _ |>.bddAbove
  have hbdd2 : BddAbove (Set.range fun k => ‖(fPoly α).eval (ζ k)‖ ^ c) :=
    Set.finite_range _ |>.bddAbove
  have hsup1 : 0 ≤ ⨆ k, ‖ζ k - 1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hsup2 : 0 ≤ ⨆ k, ‖(fPoly α).eval (ζ k)‖ ^ c := Real.iSup_nonneg fun _ => by positivity
  refine ⟨Gcirc y, inferInstance, inferInstance, inferInstance,
    piOp fun k => compr (y k) (T k), betaCirc y fun k => β (v k) (v k), Q, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the dimension
    rw [finrank_Gcirc hy]; simp
  · -- (i)
    have hdiff : Q - sumOp S₀ (piOp fun k => compr (y k) (T k)) =
        glueTo y A ∘L (Nt - piOp D) ∘L glueFrom y B := by
      ext1 z
      have h := glueTo_piOp_cutOp hy hAS T (glueFrom y B z)
      rw [hinv'] at h
      simp only [sub_apply, comp_apply, map_sub, hQ]
      rw [← h]
    have hND : ‖Nt - piOp D‖ ≤ 2 * g₀ :=
      norm_le_of_piOp (T := fun k => T k - D k) (by positivity) (fun x k => rfl) hTD
    rcases isEmpty_or_nonempty (Fin L) with hL | ⟨⟨k⟩⟩
    · have h0 : Nt - piOp D = 0 := by
        ext x k; exact hL.elim k
      rw [hdiff, h0, ContinuousLinearMap.zero_comp,
        ContinuousLinearMap.comp_zero, norm_zero]; exact hγ.le
    · have hA1 : 1 ≤ ‖A‖ := by
        have := A.le_opNorm (EuclideanSpace.single k 1)
        rw [hA, hv1] at this
        simpa using this
      have hB1 : 1 ≤ ‖B‖ := by
        have h1 := B.le_opNorm (v k)
        have h2 : B (v k) = EuclideanSpace.single k 1 := by
          rw [← hX k]; exact X.symm_apply_apply _
        rw [h2, hv1] at h1
        simpa using h1
      rw [hdiff]
      calc _ ≤ ‖A‖ * (2 * g₀ * ‖B‖) := by
            refine (opNorm_comp_le _ _).trans (mul_le_mul (norm_glueTo_le hy le_rfl hA1) ?_
              (norm_nonneg _) (norm_nonneg _))
            exact (opNorm_comp_le _ _).trans (mul_le_mul hND (norm_glueFrom_le hy le_rfl hB1)
              (norm_nonneg _) (by positivity))
        _ = 2 * g₀ * (‖A‖ * ‖B‖) := by ring
        _ ≤ 3 * g₀ * m := by
            have : ‖A‖ * ‖B‖ ≤ m := le_max_left _ _
            gcongr
            norm_num
        _ = γ := hg₀m
  · -- (ii), first estimate
    refine norm_le_of_piOp (T := fun k => compr (y k) (T k)) (by positivity) (fun x k => rfl)
      fun k => ?_
    refine (norm_compr_le _ _).trans ((hTn k).trans ?_)
    linarith [le_ciSup hbdd1 k]
  · -- (ii), second estimate
    refine norm_le_of_piOp (T := fun k => aeval (compr (y k) (T k)) (fPoly α ^ c))
      (by positivity) (fun x k => aeval_piOp_apply _ _ x k) fun k => ?_
    have h1 : ‖aeval (T k) (fPoly α ^ c)‖ ≤ ‖(fPoly α).eval (ζ k)‖ ^ c := by
      rw [map_pow]
      exact (norm_pow_le' _ hc).trans
        (pow_le_pow_left₀ (norm_nonneg _) (norm_aeval_NZeta_fPoly_le hα0 hα1 (hζ1 k)) c)
    have h2 : ‖aeval (D k) (fPoly α ^ c) - aeval (T k) (fPoly α ^ c)‖ ≤ γ := by
      have h := norm_aeval_sub_aeval_le (by norm_num) (hD32 k) (hT32 k)
        (natDegree_fPoly_pow hα0.ne' c).le
      rw [l1_fPoly_pow hα0.le (by linarith), one_mul, norm_sub_rev (D k)] at h
      calc _ ≤ (c : ℝ) * (3 / 2) ^ (c - 1) * ‖T k - D k‖ := h
        _ ≤ m * (3 * g₀) := by
            refine mul_le_mul (le_max_right _ _) ((hTD k).trans (by linarith)) (norm_nonneg _)
              hm0.le
        _ = γ := by rw [← hg₀m]; ring
    calc _ ≤ ‖aeval (D k) (fPoly α ^ c)‖ := norm_aeval_compr_le _ _ _ _
      _ ≤ ‖aeval (T k) (fPoly α ^ c)‖ + ‖aeval (D k) (fPoly α ^ c) - aeval (T k) (fPoly α ^ c)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := add_le_add (h1.trans (le_ciSup hbdd2 k)) h2
  · -- (iii), balance
    intro z z'
    rw [← hinv' z, ← hinv' z']
    have hQ1 (x) : Q (glueTo y A x) = glueTo y A (Nt x) := by simpa using hQpow 1 x
    rw [hQ1, hQ1, sumForm_glueTo hy hCy hvv hA, sumForm_glueTo hy hCy hvv hA]
    exact Finset.sum_congr rfl fun k _ =>
      congrArg _ (isBalanced_NZeta hα0 hα1 (hζ1 k) _ _)
  · -- (iii), the norm
    rw [formNorm_sumForm]
    refine max_eq_left (formNorm_betaCirc_le y (formNorm_nonneg β) fun k => ?_)
    simpa [hv1] using norm_apply_le_formNorm β (v k) (v k)
  · -- (iv), `Q^N = 0`
    ext1 z
    rw [← hinv' z, hQpow]
    have h0 : (Nt ^ N) (glueFrom y B z) = 0 := by
      refine PiLp.ext fun k => ?_
      rw [hNt, piOp_pow_apply, hT]
      simp only [NZeta_pow_self]; rfl
    rw [h0, map_zero]; rfl
  · -- (iv), `Q^{N-1}x ≠ 0`
    intro x hx h0
    rw [← hinv' (WithLp.toLp 2 (x, 0)), hQpow] at h0
    have h1 := congrArg (glueFrom y B) h0
    rw [hinv, map_zero] at h1
    refine hx ?_
    have h2 : X.symm x = 0 := by
      ext k
      have h3 : (T k ^ (N - 1)) (X.symm x k • y k) = 0 := by
        have h4 := congrArg (fun w : PiLp 2 fun _ : Fin L => EuclideanSpace ℂ (Fin N) => w k) h1
        simp only at h4
        rw [hNt, piOp_pow_apply, glueFrom_apply] at h4
        have h5 : X.symm x k • y k + (((0 : Gcirc y) k : perp (y k)) :
            EuclideanSpace ℂ (Fin N)) = X.symm x k • y k := by simp
        exact (congrArg (T k ^ (N - 1)) h5).symm.trans h4
      rw [map_smul, hT] at h3
      simp only at h3
      rw [NZeta_pow_pred hα0 hα1 (hζ1 k) hN1, smul_apply, truncShift_pow_pred hN1, smul_smul,
        smul_smul, smul_eq_zero] at h3
      have h6 : (EuclideanSpace.single ⟨N - 1, by omega⟩ 1 : EuclideanSpace ℂ (Fin N)) ≠ 0 := by
        rw [← norm_ne_zero_iff]; simp
      have h7 := h3.resolve_right h6
      have h8 : y k ⟨0, hN1⟩ ≠ 0 := by
        rw [← norm_ne_zero_iff, hy0]
        have : (0 : ℝ) < N := by exact_mod_cast hN1
        positivity
      have h9 := NZeta_coeff_pos hα0 hα1 (hζ1 k)
      have h10 : ((‖(fPoly α).eval (ζ k)‖ * (1 - ‖bZeta α (ζ k)‖ ^ 2) : ℝ) : ℂ) ^ (N - 1) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast h9.ne')
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right h8)).resolve_right h10
    exact (map_eq_zero_iff X.symm X.symm.injective).1 h2

end Replace

end InvSubset
