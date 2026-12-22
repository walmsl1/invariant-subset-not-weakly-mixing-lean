import InvSubset.IH.Model.Phi

/-!
# The model as a compression of `𝒮` (Proposition 6.2)

Paper labels: `subsec:cv-model` (Section 6.1), `subsec:cv-nilpotent` (Section 6.4),
 `lem:cv-Phi` (Lemma 6.1), `prop:cv-model` (Proposition 6.2), `eq:cv-division` (6.5), `eq:cv-Spowers` (6.14).

Paper (`sec_conversion.tex`), Section 6.1:

> **Proposition 6.2.**
> (a) `dim E_0 = L`; the operator `S_0` is diagonalizable with the `L` distinct eigenvalues
> `ζ_1, …, ζ_L`; `‖S_0‖ ≤ M`; and `p(S_0) = P_{E_0}p(𝒮)|_{E_0}` for every polynomial `p`.
> (b) `‖P_{E_0^⊥}ȷa‖ ≤ Δ‖a‖` for every `a ∈ K`.
> (c) For every polynomial `p`, `‖p(S_0)A_0 - A_0p(t)‖ ≤ wς_p` and
> `‖p(S_0)^*A_0 - A_0p(t)^*‖ ≤ 2Δ|p|₁M^{deg p}`.
> (d) For every polynomial `p`, `‖p(S_0)‖ ≤ ‖p(𝒮)‖ ≤ max{‖p(t)‖, ρ^{deg p}|p|₁} + wς_p`. Moreover, if
> `J : K → E_0` is an isometry with `‖J - ȷ‖ ≤ 2Δ`, then
> `‖p(S_0)u‖ ≤ (ρ^{deg p}|p|₁ + 2Δ‖p(𝒮)‖)‖u‖` for all `u ∈ E_0 ⊖ JK`.

**Lean** (namespace `Model`).
* (a): `finrank_E₀`; `exists_basis_eigenvectors` (a basis `(v_k)` of `E_0` with `S_0v_k = ζ_kv_k`);
  `exists_unit_eigenvectors` (the same with `‖v_k‖ = 1`);
  `norm_S₀_le`; `aeval_S₀`.
* (b): `norm_starProjection_orthogonal_inK_le`. Its main step is `norm_fst_le_of_mem_orthogonal`,
  `‖a'‖ ≤ Δ‖u‖` for `u = a' ⊕ x' ∈ E_0^⊥`.
* (c): `norm_aeval_S₀_comp_A₀_sub_le`, `norm_adjoint_aeval_S₀_comp_A₀_sub_le`.
* (d): `norm_aeval_S₀_le` (both inequalities) and `norm_aeval_S₀_apply_le`;
  `norm_aeval_S₀_apply_le_of_near` has any `δ` in place of `2Δ`. "`u ∈ E_0 ⊖ JK`" is
  `∀ a, ⟪J a, u⟫_ℂ = 0`, and `‖J - ȷ‖` is the norm in `B(K, 𝒲)`.

`deg p` is `natDegree`; for `p = 0` both sides of the estimates with `|p|₁` are `0`.

No part assumes anything about the size of `Δ` (`DEVIATIONS.md`, IH4.4). In (b) one may assume `Δ ≤ 1`,
because `‖P_{E_0^⊥}ȷa‖ ≤ ‖a‖`; then `‖a'‖ ≤ (Δ/2)‖a'‖ + (Δ/2)‖x'‖` gives `‖a'‖ ≤ Δ‖x'‖`.

**Where Lean differs from the paper** (`DEVIATIONS.md`, IH4.5).
* `P_{E_0}𝒮 = S_0P_{E_0}` (`P_S`), which is the invariance of `E_0^⊥` under `𝒮`, gives
  `p(S_0)P_{E_0} = P_{E_0}p(𝒮)` (`aeval_S₀_P`), and from this the last part of (a) and the first step of
  (c). The paper goes through `p(S_0)^* = p(𝒮)^*|_{E_0}`.
-/

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul Complex.coe_smul

/-! ### Polynomials of operators -/

section Aeval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- `p(A)x = Σ_j p_j A^j x`. -/
theorem aeval_apply_eq_sum (A : E →L[ℂ] E) (p : ℂ[X]) (x : E) :
    aeval A p x = ∑ j ∈ p.support, p.coeff j • (A ^ j) x := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Algebra.smul_def, smul_apply]

/-- If `AJ = JB`, then `p(A)J = Jp(B)`. -/
theorem aeval_apply_of_intertwine {A : E →L[ℂ] E} {B : F →L[ℂ] F} {J : F →L[ℂ] E}
    (h : ∀ x, A (J x) = J (B x)) (p : ℂ[X]) (x : F) : aeval A p (J x) = J (aeval B p x) := by
  have h1 (j : ℕ) : (A ^ j) (J x) = J ((B ^ j) x) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  simp only [aeval_apply_eq_sum, h1, map_sum, map_smul]

theorem norm_pow_apply_le (A : E →L[ℂ] E) (j : ℕ) (x : E) : ‖(A ^ j) x‖ ≤ ‖A‖ ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (A.le_opNorm _).trans (by gcongr)

theorem norm_inner_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    ‖⟪x, x⟫_ℂ‖ = ‖x‖ * ‖x‖ := by
  rw [inner_self_eq_norm_sq_to_K]; simp [sq]

/-- `p(A)^*x = Σ_j \bar p_j A^{*j} x`. -/
theorem adjoint_aeval_apply_eq_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (p : ℂ[X]) (x : H) :
    adjoint (aeval A p) x = ∑ j ∈ p.support, conj (p.coeff j) • (adjoint A ^ j) x := by
  have h1 (j : ℕ) : adjoint (A ^ j) = adjoint A ^ j := by
    rw [← star_eq_adjoint, star_pow, star_eq_adjoint]
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, aeval_apply_eq_sum, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_left, Complex.conj_conj, ← h1, adjoint_inner_left]

end Aeval

theorem l1_nonneg' (p : ℂ[X]) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `Σ_j |p_j| c_j ≤ C|p|₁` if `c_j ≤ C` for `j ≤ deg p`. -/
theorem sum_norm_coeff_mul_le (p : ℂ[X]) {c : ℕ → ℝ} {C : ℝ} (h : ∀ j ≤ p.natDegree, c j ≤ C) :
    ∑ j ∈ p.support, ‖p.coeff j‖ * c j ≤ C * l1 p := by
  rw [l1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (h j (le_natDegree_of_mem_supp j hj)) (norm_nonneg _)

/-- `‖v‖ ≤ √n max_i |v_i|` in `ℂⁿ`. -/
theorem euclidean_norm_le {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖v i‖ ≤ C) : ‖v‖ ≤ √n * C := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖v i‖ ^ 2) ≤ √(∑ _i : Fin n, C ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = √n * C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hC]

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (B : CVBlock K)

/-- The second component in `eq:cv-Spowers` (6.14), without the factor `w`, has norm at most
`√j M^{j-1}‖a‖`. -/
theorem norm_coefSeq_le (j : ℕ) (a : K) : ‖B.coefSeq j a‖ ≤ √j * B.M ^ (j - 1) * ‖a‖ := by
  have hM := B.M_pos
  have hρ := B.ρ_pos
  have h0 : ‖B.coefSeq j a‖ = ‖B.coef j a‖ := (polyIncl j).norm_map _
  rw [h0, mul_assoc]
  refine euclidean_norm_le _ (by positivity) fun i => ?_
  have hi : (i : ℕ) + (j - 1 - i) = j - 1 := by have := i.2; omega
  rw [coef_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le, ← hi, pow_add,
    mul_assoc]
  have h1 : ‖⟪B.es, (B.t ^ (j - 1 - i)) a⟫_ℂ‖ ≤ B.M ^ (j - 1 - i) * ‖a‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [B.norm_es, one_mul]
    refine (norm_pow_apply_le _ _ _).trans ?_
    gcongr
    exact B.norm_t_le_M
  rw [hi]
  gcongr
  exact B.ρ_le_M

variable {w : ℝ}

/-- `p(𝒮)ȷa = ȷp(t)a + (0 ⊕ y_a)` with `‖y_a‖ ≤ wς_p‖a‖`, from `eq:cv-Spowers` (6.14). -/
theorem exists_aeval_S_inK (hw : 0 ≤ w) (p : ℂ[X]) (a : K) :
    ∃ y : L2, aeval (B.S w) p (inK a) = inK (aeval B.t p a) + inL y ∧ ‖y‖ ≤ w * B.ς p * ‖a‖ := by
  refine ⟨∑ j ∈ p.support, p.coeff j • (w : ℂ) • B.coefSeq j a, ?_, ?_⟩
  · simp only [aeval_apply_eq_sum, S_pow_inK, map_sum, map_smul, smul_add, Finset.sum_add_distrib]
  · refine (norm_sum_le _ _).trans ?_
    rw [ς, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
    calc ‖p.coeff j‖ * (w * ‖B.coefSeq j a‖)
        ≤ ‖p.coeff j‖ * (w * (√j * B.M ^ (j - 1) * ‖a‖)) := by gcongr; exact B.norm_coefSeq_le j a
      _ = _ := by ring

omit [FiniteDimensional ℂ K] in
/-- `‖p(ρ U)x‖ ≤ ρ^{deg p}|p|₁‖x‖`. -/
theorem norm_aeval_ρ_Sh_le (p : ℂ[X]) (x : L2) :
    ‖aeval ((B.ρ : ℂ) • Sh) p x‖ ≤ B.ρ ^ p.natDegree * l1 p * ‖x‖ := by
  have hρ := B.ρ_pos
  rw [aeval_apply_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (j : ℕ) : ‖p.coeff j • (((B.ρ : ℂ) • Sh) ^ j) x‖ = ‖p.coeff j‖ * (B.ρ ^ j * ‖x‖) := by
    rw [norm_smul, _root_.smul_pow, smul_apply, norm_smul, norm_Sh_pow_apply, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]
  simp only [h]
  refine (sum_norm_coeff_mul_le p (C := B.ρ ^ p.natDegree * ‖x‖) fun j hj => ?_).trans_eq (by ring)
  gcongr
  exact B.one_lt_ρ.le

omit [FiniteDimensional ℂ K] in
/-- `p(𝒮)(0 ⊕ x) = 0 ⊕ p(ρ U)x`. -/
theorem aeval_S_inL (p : ℂ[X]) (x : L2) :
    aeval (B.S w) p (inL x) = inL (aeval ((B.ρ : ℂ) • Sh) p x) :=
  aeval_apply_of_intertwine (J := (inL : L2 →ₗᵢ[ℂ] WSpace K).toContinuousLinearMap)
    (B := (B.ρ : ℂ) • Sh) (fun x => B.S_inL w x) p x

/-- **Proposition 6.2(d)**, the bound for `𝒮`: `‖p(𝒮)‖ ≤ max{‖p(t)‖, ρ^{deg p}|p|₁} + wς_p`. -/
theorem norm_aeval_S_le (hw : 0 ≤ w) (p : ℂ[X]) :
    ‖aeval (B.S w) p‖ ≤ max ‖aeval B.t p‖ (B.ρ ^ p.natDegree * l1 p) + w * B.ς p := by
  have hM := B.M_pos
  set m := max ‖aeval B.t p‖ (B.ρ ^ p.natDegree * l1 p) with hm
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  have hς : 0 ≤ B.ς p := Finset.sum_nonneg fun j _ => by positivity
  refine opNorm_le_bound _ (by positivity) fun u => ?_
  obtain ⟨y, hy, hyn⟩ := B.exists_aeval_S_inK hw p u.fst
  have h1 : aeval (B.S w) p u = (inK (aeval B.t p u.fst) +
      inL (aeval ((B.ρ : ℂ) • Sh) p u.snd)) + inL y := by
    conv_lhs => rw [eq_inK_add_inL u, map_add, hy, aeval_S_inL]
    abel
  rw [h1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 u, mul_add]
    simp only [WithLp.add_fst, WithLp.add_snd, inK_fst, inK_snd, inL_fst, inL_snd, add_zero,
      zero_add]
    rw [← mul_pow, ← mul_pow]
    gcongr
    · exact (le_opNorm _ _).trans (by gcongr; exact le_max_left _ _)
    · exact (B.norm_aeval_ρ_Sh_le p _).trans (by gcongr; exact le_max_right _ _)
  · rw [LinearIsometry.norm_map]
    refine hyn.trans ?_
    gcongr
    exact norm_fst_le u

end CVBlock

namespace Model

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {B : CVBlock K} (𝔐 : Model B)

/-! ### Proposition 6.2(a) -/

/-- `P_{E₀}u = u` for `u ∈ E₀`. -/
theorem P_coe (u : 𝔐.E₀) : 𝔐.P (u : WSpace K) = u :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

theorem norm_P_apply_le (u : WSpace K) : ‖𝔐.P u‖ ≤ ‖u‖ := by
  simpa [P] using 𝔐.E₀.orthogonalProjectionOnto.le_of_opNorm_le
    (Submodule.orthogonalProjectionOnto_norm_le _) u

/-- `u = P_{E₀}u + P_{E₀^⊥}u`. -/
theorem P_add_starProjection (u : WSpace K) :
    (𝔐.P u : WSpace K) + 𝔐.E₀ᗮ.starProjection u = u :=
  𝔐.E₀.starProjection_add_starProjection_orthogonal u

/-- `P_{E₀}𝒮 = S₀P_{E₀}`, because `E₀^⊥` is invariant under `𝒮`. -/
theorem P_S (u : WSpace K) : 𝔐.S₀ (𝔐.P u) = 𝔐.P (𝔐.S u) := by
  have h1 : 𝔐.P (𝔐.S (𝔐.E₀ᗮ.starProjection u)) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.2
      (𝔐.S_mem_orthogonal (Submodule.starProjection_apply_mem _ _))
  conv_rhs => rw [← 𝔐.P_add_starProjection u, map_add, map_add, h1, add_zero]
  rfl

/-- `p(S₀)P_{E₀} = P_{E₀}p(𝒮)`. -/
theorem aeval_S₀_P (p : ℂ[X]) (u : WSpace K) : aeval 𝔐.S₀ p (𝔐.P u) = 𝔐.P (aeval 𝔐.S p u) :=
  aeval_apply_of_intertwine 𝔐.P_S p u

/-- **Proposition 6.2(a)**, the last part: `p(S₀) = P_{E₀}p(𝒮)|_{E₀}` for every polynomial `p`. -/
theorem aeval_S₀ (p : ℂ[X]) : aeval 𝔐.S₀ p = 𝔐.P ∘L aeval 𝔐.S p ∘L 𝔐.E₀.subtypeL := by
  ext1 u
  conv_lhs => rw [← 𝔐.P_coe u, aeval_S₀_P]
  rfl

/-- `S₀^* = 𝒮^*|_{E₀}`. -/
theorem coe_adjoint_S₀ (u : 𝔐.E₀) : (adjoint 𝔐.S₀ u : WSpace K) = adjoint 𝔐.S u := by
  have h : adjoint 𝔐.S₀ u = ⟨adjoint 𝔐.S u, 𝔐.adjoint_S_mem u.2⟩ := by
    refine ext_inner_right ℂ fun v => ?_
    rw [adjoint_inner_left, Submodule.coe_inner, Submodule.coe_inner]
    change ⟪(u : WSpace K), 𝔐.E₀.starProjection (𝔐.S v)⟫_ℂ = _
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_mem_subspace_eq_self, adjoint_inner_left]
  rw [h]

theorem coe_adjoint_S₀_pow (j : ℕ) (u : 𝔐.E₀) :
    ((adjoint 𝔐.S₀ ^ j) u : WSpace K) = (adjoint 𝔐.S ^ j) (u : WSpace K) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, coe_adjoint_S₀, ih]

/-- The vectors `h_{ζ_1}, …, h_{ζ_L}` are linearly independent. -/
theorem linearIndependent_hk : LinearIndependent ℂ 𝔐.hk := by
  refine End.eigenvectors_linearIndependent' (adjoint 𝔐.S).toLinearMap (fun k => conj (𝔐.ζ k))
    (fun _ _ h => 𝔐.ζ_inj ((starRingEnd ℂ).injective h)) _ fun k => ⟨?_, ?_⟩
  · exact End.mem_eigenspace_iff.2 (𝔐.adjoint_S_hk k)
  · exact B.h_ne_zero _ (𝔐.norm_ζ_lt k)

/-- **Proposition 6.2(a)**: `dim E₀ = L`. -/
theorem finrank_E₀ : finrank ℂ 𝔐.E₀ = 𝔐.L := by
  rw [E₀, finrank_span_eq_card 𝔐.linearIndependent_hk, Fintype.card_fin]

/-- **Proposition 6.2(a)**: `S₀` is diagonalizable with the `L` distinct eigenvalues `ζ_1, …, ζ_L`. -/
theorem exists_basis_eigenvectors :
    ∃ v : Basis (Fin 𝔐.L) ℂ 𝔐.E₀, ∀ k, 𝔐.S₀ (v k) = 𝔐.ζ k • v k := by
  -- the vectors dual to the basis `(h_{ζ_k})` of eigenvectors of `S₀^*`
  let b : Basis (Fin 𝔐.L) ℂ 𝔐.E₀ := Basis.span 𝔐.linearIndependent_hk
  have hb (k) : (b k : WSpace K) = 𝔐.hk k :=
    congrArg Subtype.val (Basis.span_apply 𝔐.linearIndependent_hk k)
  have hSb (k) : adjoint 𝔐.S₀ (b k) = conj (𝔐.ζ k) • b k := by
    apply Subtype.ext
    rw [coe_adjoint_S₀, hb, adjoint_S_hk, Submodule.coe_smul, hb]
  let v (k : Fin 𝔐.L) : 𝔐.E₀ :=
    (InnerProductSpace.toDual ℂ 𝔐.E₀).symm (LinearMap.toContinuousLinearMap (b.coord k))
  have hv (k j) : ⟪v k, b j⟫_ℂ = if j = k then 1 else 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    simp [Finsupp.single_apply]
  have hSv (k) : 𝔐.S₀ (v k) = 𝔐.ζ k • v k := by
    refine InnerProductSpace.ext_inner_right_basis b fun j => ?_
    have h1 : ⟪v k, conj (𝔐.ζ j) • b j⟫_ℂ = conj (𝔐.ζ j) * ⟪v k, b j⟫_ℂ :=
      inner_smul_right (E := 𝔐.E₀) (v k) (b j) (conj (𝔐.ζ j))
    have h2 : ⟪𝔐.ζ k • v k, b j⟫_ℂ = conj (𝔐.ζ k) * ⟪v k, b j⟫_ℂ :=
      inner_smul_left (E := 𝔐.E₀) (v k) (b j) (𝔐.ζ k)
    rw [← adjoint_inner_right, hSb, h1, h2, hv]
    split_ifs with h
    · rw [h]
    · simp
  have hv0 (k) : v k ≠ 0 := fun h => by
    have := hv k k
    rw [h, inner_zero_left, ite_eq_left rfl] at this
    exact zero_ne_one this
  have hli : LinearIndependent ℂ v :=
    End.eigenvectors_linearIndependent' 𝔐.S₀.toLinearMap 𝔐.ζ 𝔐.ζ_inj _ fun k =>
      ⟨End.mem_eigenspace_iff.2 (hSv k), hv0 k⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hli
    (by rw [Fintype.card_fin, finrank_E₀]), fun k => ?_⟩
  simpa using hSv k

/-- Unit eigenvectors of `S₀` for `ζ_1, …, ζ_L`: Proposition 6.2(a) in the form in which
Section 6.4 uses it. With `finrank_E₀` they are a basis of `E₀`. -/
theorem exists_unit_eigenvectors :
    ∃ v : Fin 𝔐.L → 𝔐.E₀, (∀ k, ‖v k‖ = 1) ∧ ∀ k, 𝔐.S₀ (v k) = 𝔐.ζ k • v k := by
  obtain ⟨v, hv⟩ := 𝔐.exists_basis_eigenvectors
  refine ⟨fun k => ((‖v k‖ : ℂ)⁻¹) • v k, fun k => ?_, fun k => ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (v.ne_zero k))]
  · rw [map_smul, hv, smul_comm]

/-- **Proposition 6.2(d)**, first inequality: `‖p(S₀)‖ ≤ ‖p(𝒮)‖`. -/
theorem norm_aeval_S₀_le_aeval_S (p : ℂ[X]) : ‖aeval 𝔐.S₀ p‖ ≤ ‖aeval 𝔐.S p‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [aeval_S₀]
  exact (𝔐.norm_P_apply_le _).trans ((aeval 𝔐.S p).le_opNorm _)

/-- **Proposition 6.2(a)**: `‖S₀‖ ≤ M`. -/
theorem norm_S₀_le : ‖𝔐.S₀‖ ≤ B.M := by
  have := 𝔐.norm_aeval_S₀_le_aeval_S X
  rw [aeval_X, aeval_X] at this
  exact this.trans 𝔐.norm_S_le

/-! ### Proposition 6.2(b) -/

omit [FiniteDimensional ℂ K] in
/-- `|[ΘG]_j| ≤ ϑ‖G‖` for `j < d`. -/
theorem norm_blaschkeProd_apply_le_ϑ (G : L2) {j : ℕ} (hj : j < B.d) :
    ‖blaschkeProd 𝔐.z Sh G j‖ ≤ 𝔐.ϑ * ‖G‖ := by
  rw [blaschkeProd_Sh_apply 𝔐.norm_z_lt]
  calc ‖∑ l ∈ Finset.range (j + 1), theta 𝔐.z (j - l) * G l‖
      ≤ ∑ l ∈ Finset.range (j + 1), ‖theta 𝔐.z (j - l)‖ * ‖G‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul]; gcongr; exact lp.norm_apply_le_norm (by simp) _ _
    _ = (∑ i ∈ Finset.range (j + 1), ‖theta 𝔐.z i‖) * ‖G‖ := by
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_range_reflect (fun i => ‖theta 𝔐.z i‖) (j + 1)
    _ ≤ _ := by
        gcongr
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 hj) fun _ _ _ => norm_nonneg _

/-- The estimate `‖Υa'‖ ≤ √d ϑ‖Φ_u‖` for `u = a' ⊕ x' ∈ E₀^⊥`. -/
theorem norm_Υ_fst_le {u : WSpace K} (hu : u ∈ 𝔐.E₀ᗮ) :
    ‖B.Υ u.fst‖ ≤ √B.d * (𝔐.ϑ * ‖𝔐.Φ u‖) := by
  obtain ⟨G, hG, hGn⟩ := 𝔐.exists_of_mem_orthogonal hu
  have hϑ := 𝔐.ϑ_pos
  refine euclidean_norm_le _ (by positivity) fun i => ?_
  rw [← hGn, ← B.Φ_apply_of_lt 𝔐.w u i.2]
  change ‖𝔐.Φ u i‖ ≤ _
  rw [hG]
  exact 𝔐.norm_blaschkeProd_apply_le_ϑ G i.2

/-- `‖a'‖ ≤ Δ‖u‖` for `u = a' ⊕ x' ∈ E₀^⊥`. -/
theorem norm_fst_le_of_mem_orthogonal {u : WSpace K} (hu : u ∈ 𝔐.E₀ᗮ) : ‖u.fst‖ ≤ 𝔐.Δ * ‖u‖ := by
  rcases le_total 1 𝔐.Δ with h1 | h1
  · exact (norm_fst_le u).trans (le_mul_of_one_le_left (norm_nonneg _) h1)
  have hw := 𝔐.w_pos
  have hρ := B.ρ_pos
  have hϑ := 𝔐.ϑ_pos
  set I := ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ with hI
  set U := ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ with hU
  set A := ‖u.fst‖ with hA
  set Y := ‖u.snd‖ with hY
  have hI0 : 0 ≤ I := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  have hA0 : 0 ≤ A := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  -- `‖Φ_u‖ ≤ ‖Υ‖‖a'‖ + w⁻¹ρ^d‖x'‖`
  have h2 : ‖𝔐.Φ u‖ ≤ U * A + 𝔐.w⁻¹ * B.ρ ^ B.d * Y := by
    change ‖B.Φ 𝔐.w u‖ ≤ _
    rw [B.Φ_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [B.norm_Υseq]
      exact (B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d)).le_opNorm _
    · rw [norm_smul, norm_Sh_pow_apply, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hw.le, Real.norm_of_nonneg hρ.le]
  -- `‖a'‖ ≤ ‖Υ⁻¹‖√d ϑ(‖Υ‖‖a'‖ + w⁻¹ρ^d‖x'‖)`
  have h3 : A ≤ I * (√B.d * (𝔐.ϑ * (U * A + 𝔐.w⁻¹ * B.ρ ^ B.d * Y))) := by
    calc A = ‖B.Υ.symm (B.Υ u.fst)‖ := by rw [B.Υ.symm_apply_apply]
      _ ≤ I * ‖B.Υ u.fst‖ :=
          (B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K).le_opNorm _
      _ ≤ _ := by
          gcongr
          exact (𝔐.norm_Υ_fst_le hu).trans (by gcongr)
  have hΔ : 𝔐.Δ = 2 * (I * √B.d * 𝔐.ϑ) * (B.ρ / 𝔐.w) * max (B.ρ ^ (B.d - 1)) U := by
    rw [Δ, CVBlock.CΥ]; ring
  set q := I * √B.d * 𝔐.ϑ with hq
  have hq0 : 0 ≤ q := by positivity
  have h4 : 1 ≤ B.ρ / 𝔐.w := (one_le_div hw).2 𝔐.w_le
  have h5 : 2 * (q * U) ≤ 𝔐.Δ := by
    rw [hΔ]
    calc 2 * (q * U) = 2 * q * 1 * U := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have h6 : 2 * (q * (𝔐.w⁻¹ * B.ρ ^ B.d)) ≤ 𝔐.Δ := by
    rw [hΔ]
    calc 2 * (q * (𝔐.w⁻¹ * B.ρ ^ B.d)) = 2 * q * (B.ρ / 𝔐.w) * B.ρ ^ (B.d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel B.d_pos, pow_succ]
          ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have h7 : A ≤ 𝔐.Δ * Y := by
    have h8 : A ≤ q * U * A + q * (𝔐.w⁻¹ * B.ρ ^ B.d) * Y := h3.trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right h5 hA0, mul_le_mul_of_nonneg_right h6 hY0,
      mul_le_mul_of_nonneg_right h1 hA0]
  exact h7.trans (mul_le_mul_of_nonneg_left (norm_snd_le u) 𝔐.Δ_nonneg)

/-- **Proposition 6.2(b)**: `‖P_{E₀^⊥}ȷa‖ ≤ Δ‖a‖` for every `a ∈ K`. -/
theorem norm_starProjection_orthogonal_inK_le (a : K) :
    ‖𝔐.E₀ᗮ.starProjection (inK a)‖ ≤ 𝔐.Δ * ‖a‖ := by
  obtain ⟨v, hv⟩ : ∃ v, v = 𝔐.E₀ᗮ.starProjection (inK a) := ⟨_, rfl⟩
  rw [← hv]
  have hvm : v ∈ 𝔐.E₀ᗮ := hv ▸ Submodule.starProjection_apply_mem _ _
  have h1 : ⟪v, v⟫_ℂ = ⟪a, v.fst⟫_ℂ := by
    have h := 𝔐.E₀ᗮ.starProjection_inner_eq_zero (inK a) v hvm
    rw [← hv, inner_sub_left, sub_eq_zero, wspace_inner, inK_fst, inK_snd, inner_zero_left,
      add_zero] at h
    exact h.symm
  have h2 : ‖v‖ * ‖v‖ ≤ 𝔐.Δ * ‖a‖ * ‖v‖ := by
    calc ‖v‖ * ‖v‖ = ‖⟪v, v⟫_ℂ‖ := by rw [norm_inner_self_eq]
      _ ≤ ‖a‖ * ‖v.fst‖ := by rw [h1]; exact norm_inner_le_norm _ _
      _ ≤ ‖a‖ * (𝔐.Δ * ‖v‖) := by gcongr; exact 𝔐.norm_fst_le_of_mem_orthogonal hvm
      _ = _ := by ring
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg 𝔐.Δ_nonneg (norm_nonneg _)
  · exact le_of_mul_le_mul_right h2 h0

/-! ### Proposition 6.2(c) -/

/-- **Proposition 6.2(c)**, first estimate: `‖p(S₀)A₀ - A₀p(t)‖ ≤ wς_p`. -/
theorem norm_aeval_S₀_comp_A₀_sub_le (p : ℂ[X]) :
    ‖aeval 𝔐.S₀ p ∘L 𝔐.A₀ - 𝔐.A₀ ∘L aeval B.t p‖ ≤ 𝔐.w * B.ς p := by
  have hM := B.M_pos
  have hw := 𝔐.w_pos
  have hς : 0 ≤ B.ς p := Finset.sum_nonneg fun j _ => by positivity
  refine opNorm_le_bound _ (by positivity) fun a => ?_
  obtain ⟨y, hy, hyn⟩ := B.exists_aeval_S_inK hw.le p a
  have h1 : (aeval 𝔐.S₀ p ∘L 𝔐.A₀ - 𝔐.A₀ ∘L aeval B.t p) a = 𝔐.P (inL y) := by
    change aeval 𝔐.S₀ p (𝔐.P (inK a)) - 𝔐.P (inK (aeval B.t p a)) = _
    rw [aeval_S₀_P, hy, map_add, add_sub_cancel_left]
  rw [h1]
  exact ((𝔐.norm_P_apply_le _).trans_eq (inL.norm_map y)).trans hyn

/-- `‖S₀^{*j}A₀a - A₀t^{*j}a‖ ≤ 2ΔM^j‖a‖`. -/
theorem norm_adjoint_S₀_pow_A₀_sub_le (j : ℕ) (a : K) :
    ‖(adjoint 𝔐.S₀ ^ j) (𝔐.A₀ a) - 𝔐.A₀ ((adjoint B.t ^ j) a)‖ ≤ 2 * 𝔐.Δ * B.M ^ j * ‖a‖ := by
  have hM := B.M_pos
  have hΔ := 𝔐.Δ_nonneg
  have hS (n : ℕ) : (adjoint 𝔐.S ^ n) (inK a) = inK ((adjoint B.t ^ n) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, clm_mul_apply, ih, B.adjoint_S_inK]
  have h1 : (((adjoint 𝔐.S₀ ^ j) (𝔐.A₀ a) - 𝔐.A₀ ((adjoint B.t ^ j) a) : 𝔐.E₀) : WSpace K) =
      𝔐.E₀ᗮ.starProjection (inK ((adjoint B.t ^ j) a)) -
        (adjoint 𝔐.S ^ j) (𝔐.E₀ᗮ.starProjection (inK a)) := by
    rw [Submodule.coe_sub, coe_adjoint_S₀_pow]
    change (adjoint 𝔐.S ^ j) (𝔐.P (inK a) : WSpace K) - (𝔐.P (inK _) : WSpace K) = _
    rw [eq_sub_of_add_eq (𝔐.P_add_starProjection (inK a)),
      eq_sub_of_add_eq (𝔐.P_add_starProjection (inK ((adjoint B.t ^ j) a))), map_sub, hS]
    abel
  change ‖(((adjoint 𝔐.S₀ ^ j) (𝔐.A₀ a) - 𝔐.A₀ ((adjoint B.t ^ j) a) : 𝔐.E₀) : WSpace K)‖ ≤ _
  rw [h1]
  have h2 : ‖𝔐.E₀ᗮ.starProjection (inK ((adjoint B.t ^ j) a))‖ ≤ 𝔐.Δ * (B.M ^ j * ‖a‖) := by
    refine (𝔐.norm_starProjection_orthogonal_inK_le _).trans ?_
    gcongr
    refine (norm_pow_apply_le _ _ _).trans ?_
    gcongr
    exact (LinearIsometryEquiv.norm_map adjoint B.t).trans_le B.norm_t_le_M
  have h3 : ‖(adjoint 𝔐.S ^ j) (𝔐.E₀ᗮ.starProjection (inK a))‖ ≤ B.M ^ j * (𝔐.Δ * ‖a‖) := by
    refine (norm_pow_apply_le _ _ _).trans ?_
    gcongr
    · exact (LinearIsometryEquiv.norm_map adjoint 𝔐.S).trans_le 𝔐.norm_S_le
    · exact 𝔐.norm_starProjection_orthogonal_inK_le a
  exact ((norm_sub_le _ _).trans (add_le_add h2 h3)).trans_eq (by ring)

/-- **Proposition 6.2(c)**, second estimate: `‖p(S₀)^*A₀ - A₀p(t)^*‖ ≤ 2Δ|p|₁M^{deg p}`. -/
theorem norm_adjoint_aeval_S₀_comp_A₀_sub_le (p : ℂ[X]) :
    ‖adjoint (aeval 𝔐.S₀ p) ∘L 𝔐.A₀ - 𝔐.A₀ ∘L adjoint (aeval B.t p)‖ ≤
      2 * 𝔐.Δ * l1 p * B.M ^ p.natDegree := by
  have hM := B.M_pos
  have hΔ := 𝔐.Δ_nonneg
  have hp := l1_nonneg' p
  refine opNorm_le_bound _ (by positivity) fun a => ?_
  have h1 : (adjoint (aeval 𝔐.S₀ p) ∘L 𝔐.A₀ - 𝔐.A₀ ∘L adjoint (aeval B.t p)) a =
      ∑ j ∈ p.support, conj (p.coeff j) •
        ((adjoint 𝔐.S₀ ^ j) (𝔐.A₀ a) - 𝔐.A₀ ((adjoint B.t ^ j) a)) := by
    rw [sub_apply, comp_apply, comp_apply, adjoint_aeval_apply_eq_sum, adjoint_aeval_apply_eq_sum,
      map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_sub]
  rw [h1]
  calc _ ≤ ∑ j ∈ p.support, ‖p.coeff j‖ * (2 * 𝔐.Δ * B.M ^ j * ‖a‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, RCLike.norm_conj]
        gcongr
        exact 𝔐.norm_adjoint_S₀_pow_A₀_sub_le j a
    _ ≤ 2 * 𝔐.Δ * B.M ^ p.natDegree * ‖a‖ * l1 p :=
        sum_norm_coeff_mul_le p fun j hj => by gcongr; exact B.one_lt_M.le
    _ = _ := by ring

/-! ### Proposition 6.2(d) -/

/-- **Proposition 6.2(d)**, first part:
`‖p(S₀)‖ ≤ ‖p(𝒮)‖ ≤ max{‖p(t)‖, ρ^{deg p}|p|₁} + wς_p`. -/
theorem norm_aeval_S₀_le (p : ℂ[X]) :
    ‖aeval 𝔐.S₀ p‖ ≤ ‖aeval 𝔐.S p‖ ∧
      ‖aeval 𝔐.S p‖ ≤ max ‖aeval B.t p‖ (B.ρ ^ p.natDegree * l1 p) + 𝔐.w * B.ς p :=
  ⟨𝔐.norm_aeval_S₀_le_aeval_S p, B.norm_aeval_S_le 𝔐.w_pos.le p⟩

/-- **Proposition 6.2(d)**, second part, with any number `δ` in place of `2Δ`: if `J : K → E₀` is an
isometry with `‖J - ȷ‖ ≤ δ`, then `‖p(S₀)u‖ ≤ (ρ^{deg p}|p|₁ + δ‖p(𝒮)‖)‖u‖` for `u ∈ E₀ ⊖ JK`. -/
theorem norm_aeval_S₀_apply_le_of_near {δ : ℝ} (J : K →ₗᵢ[ℂ] 𝔐.E₀)
    (hJ : ‖𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap‖ ≤ δ)
    (p : ℂ[X]) {u : 𝔐.E₀} (hu : ∀ a, ⟪J a, u⟫_ℂ = 0) :
    ‖aeval 𝔐.S₀ p u‖ ≤ (B.ρ ^ p.natDegree * l1 p + δ * ‖aeval 𝔐.S p‖) * ‖u‖ := by
  have hρ := B.ρ_pos
  have hp := l1_nonneg' p
  obtain ⟨v, hv⟩ : ∃ v : WSpace K, v = u := ⟨_, rfl⟩
  have hvu : ‖v‖ = ‖u‖ := by rw [hv]; rfl
  -- `⟨a', a⟩ = ⟨u, ȷa⟩ = ⟨u, (ȷ - J)a⟩`, hence `‖a'‖ ≤ δ‖u‖`
  have h1 : ‖v.fst‖ ≤ δ * ‖v‖ := by
    have hδ : 0 ≤ δ := (norm_nonneg
      (𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap)).trans hJ
    have hJv : ‖(J v.fst : WSpace K) - inK v.fst‖ ≤ δ * ‖v.fst‖ := le_of_opNorm_le _ hJ v.fst
    have h2 : ⟪v.fst, v.fst⟫_ℂ = -⟪(J v.fst : WSpace K) - inK v.fst, v⟫_ℂ := by
      have h3 : ⟪(J v.fst : WSpace K), v⟫_ℂ = 0 := by rw [hv]; exact hu _
      rw [inner_sub_left, h3, zero_sub, neg_neg, wspace_inner, inK_fst, inK_snd, inner_zero_left,
        add_zero]
    have h4 : ‖v.fst‖ * ‖v.fst‖ ≤ δ * ‖v‖ * ‖v.fst‖ := by
      calc ‖v.fst‖ * ‖v.fst‖ = ‖⟪v.fst, v.fst⟫_ℂ‖ := by rw [norm_inner_self_eq]
        _ ≤ ‖(J v.fst : WSpace K) - inK v.fst‖ * ‖v‖ := by
            rw [h2, norm_neg]; exact norm_inner_le_norm _ _
        _ ≤ δ * ‖v.fst‖ * ‖v‖ := by gcongr
        _ = _ := by ring
    rcases (norm_nonneg v.fst).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg hδ (norm_nonneg _)
    · exact le_of_mul_le_mul_right h4 h0
  have h5 : aeval 𝔐.S₀ p u =
      𝔐.P (aeval 𝔐.S p (inK v.fst) + inL (aeval ((B.ρ : ℂ) • Sh) p v.snd)) := by
    rw [← B.aeval_S_inL (w := 𝔐.w), ← map_add, ← eq_inK_add_inL, ← aeval_S₀_P, hv, P_coe]
  rw [h5, ← hvu]
  calc _ ≤ ‖aeval 𝔐.S p (inK v.fst)‖ + ‖aeval ((B.ρ : ℂ) • Sh) p v.snd‖ := by
        refine (𝔐.norm_P_apply_le _).trans ((norm_add_le _ _).trans_eq ?_)
        rw [inL.norm_map]
    _ ≤ ‖aeval 𝔐.S p‖ * (δ * ‖v‖) + B.ρ ^ p.natDegree * l1 p * ‖v‖ := by
        refine add_le_add ?_ ((B.norm_aeval_ρ_Sh_le p _).trans ?_)
        · refine (le_opNorm _ _).trans ?_
          rw [inK.norm_map]
          gcongr
        · gcongr; exact norm_snd_le v
    _ = _ := by ring

/-- **Proposition 6.2(d)**, second part: if `J : K → E₀` is an isometry with `‖J - ȷ‖ ≤ 2Δ`, then
`‖p(S₀)u‖ ≤ (ρ^{deg p}|p|₁ + 2Δ‖p(𝒮)‖)‖u‖` for all `u ∈ E₀ ⊖ JK`. -/
theorem norm_aeval_S₀_apply_le (J : K →ₗᵢ[ℂ] 𝔐.E₀)
    (hJ : ‖𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap‖ ≤ 2 * 𝔐.Δ)
    (p : ℂ[X]) {u : 𝔐.E₀} (hu : ∀ a, ⟪J a, u⟫_ℂ = 0) :
    ‖aeval 𝔐.S₀ p u‖ ≤ (B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * ‖aeval 𝔐.S p‖) * ‖u‖ :=
  𝔐.norm_aeval_S₀_apply_le_of_near J hJ p hu

end Model

end InvSubset
