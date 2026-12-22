import Mathlib

/-!
# An isometry near `A` when `A*A` is near `I` (Theorem 6.3(d); Theorem 6.8, Step (4b))

Paper labels: `thm:cv-modelform` (Theorem 6.3), `thm:conversion-form` (Theorem 6.8).

Paper (`sec_conversion.tex`). The step occurs twice, and is not a
numbered statement.

* Theorem 6.3(d): "If `Δ ≤ 1/2`, then `Ĵ = A_0(A_0^*A_0)^{-1/2}` is an isometry of `K` into `E_0`
  with `‖Ĵ - A_0‖ ≤ Δ²` […]"; in its proof, "`(1 - Δ²)I ≤ A_0^*A_0 […] ≤ I`", and
  "`‖(A_0^*A_0)^{-1/2} - I‖ ≤ (1 - Δ²)^{-1/2} - 1 ≤ Δ²`, because `Δ² ≤ 1/4`. As `‖A_0‖ ≤ 1`, we get
  `‖Ĵ - A_0‖ ≤ Δ²`".
* Theorem 6.8, Step (4b): "Hence `‖A^*A - I‖ ≤ 2ε_2 + ε_2² ≤ 3ε_2 ≤ 1/6`, the operator
  `J = A(A^*A)^{-1/2}` is an isometry of `K` into `E`, and, since `|s^{-1/2} - 1| ≤ |s - 1|` for
  real numbers `s ≥ 1/2`, `‖J - A‖ ≤ (1 + ε_2) 3ε_2 ≤ 4ε_2`."

Lean: `exists_linearIsometry_near`, with `ε = Δ²`, `‖A_0‖ ≤ 1` for the first use and `ε = 3ε_2`,
`‖A‖ ≤ 1 + ε_2` for the second.

**The proof is the paper's.** `J = A(A^*A)^{-1/2}`, where `(A^*A)^{-1/2}` is given by the continuous
functional calculus of the self-adjoint operator `A^*A`, whose spectrum lies in `[1 - ε, 1 + ε]`.
The scalar inequality is `abs_inv_sqrt_sub_one_le`. The only difference: Theorem 6.3(d) uses the
operator inequalities `(1 - Δ²)I ≤ A_0^*A_0 ≤ I`, here replaced by the norm bound
`‖A_0^*A_0 - I‖ ≤ Δ²`, which follows from them, as in Step (4b).
-/

open ContinuousLinearMap

noncomputable section

namespace InvSubset

/-- `|s^{-1/2} - 1| ≤ |s - 1|` for `s ≥ 1/2`. -/
theorem abs_inv_sqrt_sub_one_le {s : ℝ} (hs : 1 / 2 ≤ s) : |(√s)⁻¹ - 1| ≤ |s - 1| := by
  have hs0 : 0 < s := by linarith
  have hr : 0 < √s := Real.sqrt_pos.2 hs0
  have hr1 : 1 / 2 ≤ √s := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : √s * √s = s := Real.mul_self_sqrt hs0.le
  -- `s - 1 = (√s - 1)(√s + 1)` and `s^{-1/2} - 1 = -(√s - 1)/√s`, and `√s(√s + 1) ≥ 1`
  have h1 : (√s)⁻¹ - 1 = -((√s - 1) * (√s)⁻¹) := by field_simp; ring
  have h2 : s - 1 = (√s - 1) * (√s + 1) := by linear_combination -hsq
  rw [h1, abs_neg, h2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hr),
    abs_of_pos (by linarith : 0 < √s + 1)]
  gcongr
  rw [inv_le_iff_one_le_mul₀ hr]
  nlinarith

/-- If `‖A^*A - I‖ ≤ ε ≤ 1/2`, there is an isometry `J` with `‖J - A‖ ≤ ‖A‖ε`, namely
`J = A(A^*A)^{-1/2}`. Used in Theorem 6.3(d) and in Step (4b) of Theorem 6.8. -/
theorem exists_linearIsometry_near {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : K →L[ℂ] E) {ε : ℝ} (hε : ε ≤ 1 / 2) (hA : ‖adjoint A ∘L A - 1‖ ≤ ε) :
    ∃ J : K →ₗᵢ[ℂ] E, ‖J.toContinuousLinearMap - A‖ ≤ ‖A‖ * ε := by
  set h : K →L[ℂ] K := adjoint A ∘L A with hh
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA
  have hsa : IsSelfAdjoint h := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', hh, adjoint_comp, adjoint_adjoint]
  have hspec : ∀ s ∈ spectrum ℝ h, |s - 1| ≤ ε := fun s hs => by
    have h1 : s - 1 ∈ spectrum ℝ (h - 1) := by
      have := spectrum.sub_singleton_eq h (1 : ℝ)
      rw [map_one] at this
      rw [← this]; exact Set.sub_mem_sub hs rfl
    calc |s - 1| ≤ ‖h - 1‖ * ‖(1 : K →L[ℂ] K)‖ := spectrum.norm_le_norm_mul_of_mem h1
      _ ≤ ‖h - 1‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ ε := by rwa [mul_one]
  have hhalf : ∀ s ∈ spectrum ℝ h, 1 / 2 ≤ s := fun s hs => by
    have := (abs_le.1 (hspec s hs)).1; linarith
  have hcont : ContinuousOn (fun s : ℝ => (√s)⁻¹) (spectrum ℝ h) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun s hs =>
      (Real.sqrt_pos.2 (by linarith [hhalf s hs])).ne'
  -- `B = (A*A)^{-1/2}`
  set B : K →L[ℂ] K := cfc (fun s : ℝ => (√s)⁻¹) h with hB
  have hBsa : adjoint B = B := (ContinuousLinearMap.isSelfAdjoint_iff').1 (cfc_predicate _ h)
  have hB1 : ‖B - 1‖ ≤ ε := by
    have : B - 1 = cfc (fun s : ℝ => (√s)⁻¹ - 1) h := by
      rw [cfc_sub (fun s : ℝ => (√s)⁻¹) (fun _ => 1) h hcont continuousOn_const, cfc_const_one ℝ h]
    rw [this]
    exact norm_cfc_le hε0 fun s hs => (abs_inv_sqrt_sub_one_le (hhalf s hs)).trans (hspec s hs)
  have hBhB : B * (h * B) = 1 := by
    have h1 : h * B = cfc (fun s : ℝ => s * (√s)⁻¹) h := by
      rw [cfc_mul (fun s => s) _ h continuousOn_id hcont, cfc_id' ℝ h]
    rw [h1, hB, ← cfc_mul (fun s : ℝ => (√s)⁻¹) (fun s => s * (√s)⁻¹) h hcont
      (continuousOn_id.mul hcont), ← cfc_one ℝ h]
    refine cfc_congr fun s hs => ?_
    have hs0 : 0 < s := by linarith [hhalf s hs]
    have hr := (Real.sqrt_pos.2 hs0).ne'
    have hsq : √s * √s = s := Real.mul_self_sqrt hs0.le
    simp only [Pi.one_apply]
    field_simp
    linarith [hsq]
  have hiso : adjoint (A ∘L B) ∘L (A ∘L B) = 1 := by
    rw [adjoint_comp, hBsa]; exact hBhB
  refine ⟨⟨(A ∘L B).toLinearMap, (norm_map_iff_adjoint_comp_self (A ∘L B)).2 hiso⟩, ?_⟩
  have : (⟨(A ∘L B).toLinearMap, (norm_map_iff_adjoint_comp_self (A ∘L B)).2 hiso⟩ :
      K →ₗᵢ[ℂ] E).toContinuousLinearMap - A = A ∘L (B - 1) := by
    ext x; simp
  rw [this]
  exact (opNorm_comp_le _ _).trans (by gcongr)

end InvSubset
