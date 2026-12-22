/-
InvSubset/IH/Appendix/Corollary.lean — Corollary A.2, `appendixA : AppendixA`.

Paper labels: `app:bcnr` (Appendix A), `cor:bw-HC` (Corollary A.2), `thm:bw-witness` (Theorem A.1),
`thm:towers` (Theorem 3.5(b)).

Paper (`app_bcnr.tex`):

  "Corollary A.2. Let T be the limit operator of a tower with (B1) and (B2), and suppose that T is hypercyclic. Then T
   satisfies the Hypercyclicity Criterion; equivalently, T ⊕ T is hypercyclic. In particular, every operator on ℓ²
   obtained in the proof of [BCNR, Theorem A] satisfies the Hypercyclicity Criterion."

  Proof: "For n_0 = 3 the vector x_0 of Theorem A.1 exists, since d_{n_0} ≥ 2 […], and it is cyclic for T by Theorem 3.5(b).
   Theorem A.1 gives polynomials Π_i and vectors w_i with Π_i(T)x_0 → 0, w_i → 0, and Π_i(T)w_i → x_0 as i → ∞. By [Grivaux 2019,
   Proposition 4.2], a hypercyclic operator with a cyclic vector x_0 and such sequences satisfies the Hypercyclicity
   Criterion; the equivalence is [Bès–Peris 1999, Theorem 2.3]."

Lean: `n_0 = 3` and `a_0 = T_3e_3/‖T_3e_3‖`. The two citations are the theorems `satisfiesHC_of_witness` and
`exists_isHypercyclic_prodMap` of `InvSubset/Dynamics/Witness.lean`. The last sentence of the corollary is about the preprint
[BCNR] and is not formalized (DEVIATIONS SA3).
-/
import InvSubset.IH.Appendix.Witness
import InvSubset.IH.Cyclic.Cyclic
import InvSubset.Dynamics.Witness

open Polynomial Filter Topology Module

noncomputable section

namespace InvSubset

/-- "The vector `x_0` of Theorem A.1 exists, since `d_{n_0} ≥ 2`": a unit vector in `ran T_n`. -/
lemma HTower.exists_unit_mem_range (𝔗 : HTower) {n : ℕ} (hd : 2 ≤ 𝔗.d n) :
    ∃ a : 𝔗.K n, ‖a‖ = 1 ∧ a ∈ LinearMap.range (𝔗.T n).toLinearMap := by
  have hne : 𝔗.T n (𝔗.e n) ≠ 0 := by
    have h := (𝔗.isBlock n).powBasis.ne_zero ⟨1, hd⟩
    rwa [IsBlock.powBasis_apply, pow_one] at h
  refine ⟨((‖𝔗.T n (𝔗.e n)‖ : ℝ) : ℂ)⁻¹ • 𝔗.T n (𝔗.e n), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · exact Submodule.smul_mem _ _ ⟨𝔗.e n, rfl⟩

/-- **Corollary A.2**, without its last sentence: a hypercyclic limit operator `T` of a tower with (B1) and (B2)
satisfies the Hypercyclicity Criterion, and `T ⊕ T` is hypercyclic. -/
theorem appendixA : AppendixA := by
  rintro 𝔗 h𝔗 ι hι T hT ⟨z, hz⟩
  obtain ⟨𝔅⟩ := h𝔗.exists_data
  have hT' : IsLimitOp 𝔗 ι T := hT
  obtain ⟨a₀, ha₀, hran⟩ := 𝔗.exists_unit_mem_range (𝔅.two_le_d (n := 3) (by norm_num))
  have hx₀ : ι 3 a₀ ≠ 0 := by
    rw [← norm_ne_zero_iff, LinearIsometry.norm_map, ha₀]; exact one_ne_zero
  have : Nontrivial L2 := ⟨⟨_, _, hx₀⟩⟩
  have hHC : SatisfiesHC T := satisfiesHC_of_witness hz (towerCyclicity 𝔗 ι hι T hT _ hx₀)
    fun ε hε => 𝔅.exists_witness_lt hι hT' (by norm_num) le_rfl ha₀ hran hε
  exact ⟨hHC, exists_isHypercyclic_prodMap hz hHC⟩

end InvSubset
