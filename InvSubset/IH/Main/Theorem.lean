/-
InvSubset/IH/Main/Theorem.lean — Theorem 1.1, from Theorem 3.5(b).

Paper labels: `thm:main` (Theorem 1.1), `subsec:proofmain` (Section 7.2), `subsec:construction` (Section 7.1),
`lem:construction` (Lemma 7.1), `lem:tower` (Lemma 7.2), `thm:conversion-form` (Theorem 6.8),
`thm:towers` (Theorem 3.5), `lem:limitform` (Lemma 2.5), `eq:limitform` (2.2), `eq:tw-iota` (3.2),
`lem:balanced` (Lemma 2.2), `def:balanced` (Definition 2.1).

Paper (`inverse_hyp.tex`):

  Theorem 1.1. "Let 0 < α < 1/2. There is a bounded operator T on ℓ² with ‖T‖ ≤ 3 such that
   the operator R = (1−α)I + αT has the following properties.
   (i) R is invertible.
   (ii) Every nonzero vector of ℓ² is hypercyclic for R and for R*.
   (iii) There is a bounded bilinear form β ≠ 0 on ℓ² such that β(Rx,y) = β(x,Ry) for all x, y ∈ ℓ².
   Consequently R ⊕ R has no cyclic vector, neither R nor R⁻¹ is weakly mixing or satisfies the
   Hypercyclicity Criterion, and R⁻¹ is strongly hypercyclic."

  Section 7.1: "Since (1−α)/α > 1, we can fix τ_0 ∈ (0,1] with 1+2τ_0 < (1−α)/α."

  Proof of Theorem 1.1 (Section 7.2): "Let T be the limit operator of the tower of Section 7.1 […], and let
   R = f(T) = (1−α)I + αT. By Theorem 3.5(a), ‖T‖ ≤ 1+τ_0+η̃_0 ≤ […] = 1+2τ_0. Hence ‖T‖ ≤ 3 and
   ‖T‖ < (1−α)/α.
   (i) R = (1−α)(I + (α/(1−α))T) and ‖(α/(1−α))T‖ < 1, so R is invertible.
   (ii) Every q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0 equals q_n for infinitely many n. By Theorem 3.5(d), every nonzero
   vector of ℓ² is hypercyclic for f(T) = R and for f(T)* […] = R*.
   (iii) We apply Lemma 2.5 with H = ℓ² […]. So there is a bounded bilinear form β on ℓ², balanced for T, with
   ‖β‖ ≤ 5 and, by (2.2) for n = 0, |β(ι_0 1, ι_0 1) − 1| ≤ 5/28. In particular β ≠ 0. A form which is balanced
   for T is balanced for every polynomial in T (Definition 2.1), hence for R.
   The consequences. By Lemma 2.2(a) and (b), R ⊕ R has no cyclic vector and R is not weakly mixing. By
   Lemma 2.2(c), β is balanced for R⁻¹ as well, so the same holds for R⁻¹. An operator A which satisfies the
   Hypercyclicity Criterion has the property that A ⊕ A is hypercyclic [Bès–Peris 1999]; so neither R nor R⁻¹
   satisfies it. Finally, let U ⊆ ℓ² be a nonempty open set and x ≠ 0. By (ii) there is n ≥ 0 with Rⁿx ∈ U, that
   is, x ∈ (R⁻¹)ⁿ(U). So R⁻¹ is strongly hypercyclic."

Lean: `mainTheorem_of_towerCyclicity`. Its one argument is `TowerCyclicity` (Theorem 3.5(b)), which is proved in
`InvSubset/IH/Cyclic/Cyclic.lean` (`towerCyclicity`); `Solution.lean` puts the two together, so that
`Solution.mainTheorem` has no hypothesis. Theorem 6.8 (`conversion_form`) is used inside
`exists_tower_forms`. The proof is the paper's, in its order. Differences: `DEVIATIONS.md`, IH10.1–IH10.4.
-/
import InvSubset.IH.Construction.Forms
import InvSubset.IH.Forms.LimitApprox
import InvSubset.IH.Tower.Hypercyclic
import InvSubset.IH.Tower.Limit
import InvSubset.IH.Tower.Embed
import InvSubset.IH.Nilpotent.NZeta
import InvSubset.Dynamics.Criterion
import InvSubset.Dynamics.Balanced

open Polynomial Filter Topology Module

noncomputable section

namespace InvSubset

/-! ### Three small facts -/

/-- A bilinear form with `‖β x y‖ ≤ C‖x‖‖y‖` is jointly continuous. -/
theorem continuous_of_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) {C : ℝ} (hb : ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) :
    Continuous fun p : X × X => β p.1 p.2 :=
  (β.mkContinuous₂ C hb).continuous₂

/-- The choice of `τ_0` (Section 7.1): "Since `(1−α)/α > 1`, we can fix `τ_0 ∈ (0,1]` with
`1+2τ_0 < (1−α)/α`." -/
lemma exists_tau_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 1 + 2 * τ₀ < (1 - α) / α := by
  have h : 1 < (1 - α) / α := by rw [lt_div_iff₀ h0]; linarith
  refine ⟨min 1 (((1 - α) / α - 1) / 4), lt_min one_pos (by linarith), min_le_left _ _, ?_⟩
  linarith [min_le_right 1 (((1 - α) / α - 1) / 4)]

/-- **Theorem 1.1(i).** If `‖T‖ < (1−α)/α`, then `R = f(T) = (1−α)(I + (α/(1−α))T)` is invertible, because
`‖(α/(1−α))T‖ < 1` (Neumann series). -/
theorem exists_equiv_aeval_fPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {T : E →L[ℂ] E} (hT : ‖T‖ < (1 - α) / α) :
    ∃ R : E ≃L[ℂ] E, (R : E →L[ℂ] E) = aeval T (fPoly α) := by
  have h1' : 0 < 1 - α := by linarith
  have hne : ((1 - α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1'.ne'
  have hlt : ‖-(((α / (1 - α) : ℝ) : ℂ) • T)‖ < 1 := by
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc α / (1 - α) * ‖T‖ < α / (1 - α) * ((1 - α) / α) := by gcongr
      _ = 1 := by field_simp
  have hu : IsUnit (aeval T (fPoly α)) := by
    have h : aeval T (fPoly α) =
        ((1 - α : ℝ) : ℂ) • (1 - -(((α / (1 - α) : ℝ) : ℂ) • T)) := by
      rw [aeval_fPoly, sub_neg_eq_add, smul_add, smul_smul, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ h1'.ne']
    rw [h]
    exact (isUnit_one_sub_of_norm_lt_one hlt).smul (Units.mk0 _ hne)
  obtain ⟨u, hu⟩ := hu
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℂ E u, by rw [← hu]; ext x; rfl⟩

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1** (`thm:main`), from Theorem 3.5(b), the argument `TowerCyclicity`, which `towerCyclicity`
proves. -/
theorem mainTheorem_of_towerCyclicity (hTC : TowerCyclicity) : MainTheorem := by
  intro α h0 h1
  obtain ⟨τ₀, hτ0, hτ1, hτ⟩ := exists_tau_zero h0 h1
  -- the tower of Section 7.1 with its forms, and its limit operator `T`
  obtain ⟨𝔗, 𝔠, β, err, hT0, hη, hq, hbal, hβ5, hcomp, hsum, htsum, hβ0⟩ :=
    exists_tower_forms h0 h1 hτ0 hτ1
  obtain ⟨ι, hι⟩ := 𝔗.exists_embedding
  obtain ⟨T, hT⟩ := 𝔗.exists_isLimitOp hι
  -- `‖T‖ ≤ 1 + τ_0 + η̃_0 ≤ 1 + 2τ_0`
  have hT' : ‖T‖ ≤ 1 + 2 * τ₀ := by
    have := hT.norm_le_iSup.trans 𝔗.iSup_norm_T_le
    rw [hT0] at this
    linarith
  have hTlt : ‖T‖ < (1 - α) / α := hT'.trans_lt hτ
  -- (i)
  obtain ⟨R, hR⟩ := exists_equiv_aeval_fPoly h0 (by linarith) hTlt
  -- (ii), by Theorem 3.5(d)
  have hhc : ∀ x : L2, x ≠ 0 → IsHypercyclic (R : L2 →L[ℂ] L2) x ∧
      IsHypercyclic (ContinuousLinearMap.adjoint (R : L2 →L[ℂ] L2)) x := by
    rw [hR]
    exact 𝔠.hypercyclic hTC h0 h1 hι hT hq
  -- (iii), by Lemma 2.5
  obtain ⟨b, hb1, hb2, hb3, -⟩ := exists_limitForm_approx_of_formNorm_le 𝔗.V ι hι.1 T 𝔗.T
    hι.dense_iUnion hT β hbal hsum hcomp (by norm_num) hβ5
  have hb0 : b ≠ 0 := by
    rintro rfl
    -- `|β(ι_0 e_0, ι_0 e_0) − 1| ≤ 5/28`
    have h2 := hb1 0 (𝔗.e 0) (𝔗.e 0)
    simp only [hβ0, 𝔗.e_norm 0, mul_one, zero_add] at h2
    have h3 := h2.trans htsum
    norm_num at h3
  have hbR : IsBalanced b (R : L2 →L[ℂ] L2) := by
    rw [hR]
    exact hb3.aeval (fPoly α)
  -- the consequences, by Lemma 2.2
  have hbc := continuous_of_bound b hb2
  refine ⟨T, by linarith, hTlt, R, hR.trans (aeval_fPoly α T), hhc, ⟨b, hb0, ⟨5, hb2⟩, hbR⟩,
    not_isCyclic_prodMap_of_balanced _ b hbc hb0 hbR,
    not_weaklyMixing_of_balanced _ b hbc hb0 hbR, not_HC_of_balanced _ b hbc hb0 hbR,
    not_weaklyMixing_of_balanced _ b hbc hb0 hbR.symm, not_HC_of_balanced _ b hbc hb0 hbR.symm,
    (isStronglyHypercyclic_iff R.symm).2 fun x hx => ?_⟩
  rw [ContinuousLinearEquiv.symm_symm]
  exact (hhc x hx).1

end InvSubset
