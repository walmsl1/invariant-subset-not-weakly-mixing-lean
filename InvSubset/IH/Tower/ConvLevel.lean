/-
InvSubset/IH/Tower/ConvLevel.lean — tests across a conversion step (Lemma 3.2), and a conversion
step as a level of a tower (Lemma 3.4).

Paper labels: `lem:testsconv` (Lemma 3.2), `lem:convlevel` (Lemma 3.4), `def:convstep` (Definition 3.1),
`def:tower` (Definition 3.3), `eq:tests` (3.1).

Paper (`sec_towers.tex`):

  Lemma 3.2. "Let (K,t,e) be a block of dimension d, let (E,S,v), J, and c be a conversion step for (K,t,e)
   with parameters (ρ,η) and any target, and let θ ∈ (0,1]. For all p_+,p_− ∈ 𝒯_θ(K,t) there is
   g ∈ 𝒯_θ(E,S) with ‖g(S) − ½J(p_+(t)+p_−(t))J^*‖ ≤ 2(ρ^d+η)θ."

  Lemma 3.4. "Let (K,t,e) be a block of dimension d, let q be a polynomial with deg q < d, and let
   τ,η,θ ∈ (0,1]. Let (E,S,v), J, and c be a conversion step for (K,t,e) with target q and parameters
   ((1+τ)^{1/d},η), and suppose that c ≤ dim E. Put (K_n,T_n,e_n) = (K,t,e), (K_{n+1},T_{n+1},e_{n+1}) =
   (E,S,v), V_n = J, W_n^+ = W_n^− = J^*, τ_n = τ, η_{n+1} = η, θ_n = θ_{n+1} = θ, ν_{n+1} = 6θ, q_n = q,
   c_n = c. Then d_{n+1} ≥ max{d_n,c_n}, and the assertions of (H1), of (H3), of the first sentence of (H4),
   and of (H6) hold for these data."

Lean: a conversion step is two blocks `IsBlock t e d`, `IsBlock S v d'` and `HoldsL α t d S J q c ρ η`
(`IH/Common.lean`); `d' = dim E`. `HoldsL.exists_test` is Lemma 3.2 and `HoldsL.convlevel` is Lemma 3.4, with
(H1), (H3), (H4), (H6) in the form of the fields of `HTower` and `ConvData`, for `Wp = Wm = J^*`.
The proofs are the paper's. Differences: DEVIATIONS IH2.4.
-/
import InvSubset.IH.Tower.Basic

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Lemma 3.2 -/

lemma aeval_C_mul_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : F →L[ℂ] F)
    (c : ℂ) (r : ℂ[X]) : aeval A (C c * r) = c • aeval A r := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-- The proof of Lemma 3.2, for a contraction `J`, any `S` and any constant `M ≥ 0` with
`‖p(S) − Jp(t)J^*‖ ≤ M|p|₁` for `deg p ≤ d`. In Lemma 3.2, `M = ρ^d + η`. -/
theorem tests_conversion {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {t : K →L[ℂ] K} {S : E →L[ℂ] E} (J : K →L[ℂ] E) (hJ : ‖J‖ ≤ 1) {d d' : ℕ} (hdd : d ≤ d')
    {M θ : ℝ} (hM : 0 ≤ M) (h37 : ∀ p : ℂ[X], p.natDegree ≤ d →
      ‖aeval S p - J ∘L aeval t p ∘L ContinuousLinearMap.adjoint J‖ ≤ M * l1 p)
    {pp pm : ℂ[X]} (hpp : pp ∈ Tests t d θ) (hpm : pm ∈ Tests t d θ) :
    ∃ g ∈ Tests S d' θ, ‖aeval S g - (1 / 2 : ℂ) •
      (J ∘L aeval t pp ∘L ContinuousLinearMap.adjoint J +
        J ∘L aeval t pm ∘L ContinuousLinearMap.adjoint J)‖ ≤ 2 * M * θ := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hpp
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hpm
  have hd : 0 < d := by omega
  set p : ℂ[X] := C (1 / 2 : ℂ) * (pp + pm) with hp
  have hl1C : ∀ (c : ℂ) (r : ℂ[X]), l1 (C c * r) ≤ ‖c‖ * l1 r := by
    intro c r
    exact (Gadget.l1_C_mul c r).le
  have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hpdvd : X ^ 2 ∣ p := dvd_mul_of_dvd_right (dvd_add hp1 hm1) _
  have hpdeg : p.natDegree < d :=
    (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt hp2 hm2))
  have hpl1 : l1 p ≤ θ := by
    refine (hl1C _ _).trans ?_
    rw [hn2]
    have := Gadget.l1_add_le pp pm
    linarith
  have hpt : ‖aeval t p‖ ≤ 1 := by
    rw [hp, aeval_C_mul_clm, map_add, norm_smul, hn2]
    have := norm_add_le (aeval t pp) (aeval t pm)
    linarith
  -- the target is `J p(t) J^*`
  have htar : (1 / 2 : ℂ) • (J ∘L aeval t pp ∘L ContinuousLinearMap.adjoint J +
      J ∘L aeval t pm ∘L ContinuousLinearMap.adjoint J) =
      J ∘L aeval t p ∘L ContinuousLinearMap.adjoint J := by
    rw [hp, aeval_C_mul_clm, map_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [htar]
  set Y := J ∘L aeval t p ∘L ContinuousLinearMap.adjoint J with hY
  have hY1 : ‖Y‖ ≤ 1 := by
    have h1 := ContinuousLinearMap.opNorm_comp_le J (aeval t p ∘L ContinuousLinearMap.adjoint J)
    have h2 := ContinuousLinearMap.opNorm_comp_le (aeval t p) (ContinuousLinearMap.adjoint J)
    have h3 : ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hJ
    have h4 : ‖aeval t p‖ * ‖ContinuousLinearMap.adjoint J‖ ≤ 1 :=
      (mul_le_mul hpt h3 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact h1.trans ((mul_le_mul hJ (h2.trans h4) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hdiff : ‖aeval S p - Y‖ ≤ M * θ := by
    refine (h37 p hpdeg.le).trans ?_
    exact mul_le_mul_of_nonneg_left hpl1 hM
  have hMθ : 0 ≤ M * θ := mul_nonneg hM ((Grid.l1_nonneg p).trans hpl1)
  -- `g = p / max{1, ‖p(S)‖}`
  set m : ℝ := max 1 ‖aeval S p‖ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  have hmn : ‖((m⁻¹ : ℝ) : ℂ)‖ = m⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm0)]
  have hmi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hgS : ‖aeval S (C ((m⁻¹ : ℝ) : ℂ) * p) - aeval S p‖ ≤ M * θ := by
    have h1 : aeval S (C ((m⁻¹ : ℝ) : ℂ) * p) - aeval S p =
        (((m⁻¹ - 1 : ℝ)) : ℂ) • aeval S p := by
      rw [aeval_C_mul_clm]; push_cast; rw [sub_smul, one_smul]
    rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h2 : ‖aeval S p‖ ≤ 1 + M * θ := by
      have := norm_le_norm_add_norm_sub' (aeval S p) Y
      linarith
    have h3 : m ≤ 1 + M * θ := max_le (by linarith) h2
    have h4 : (1 - m⁻¹) * ‖aeval S p‖ ≤ (1 - m⁻¹) * m :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have h5 : (1 - m⁻¹) * m = m - 1 := by field_simp
    linarith
  refine ⟨C ((m⁻¹ : ℝ) : ℂ) * p, ⟨dvd_mul_of_dvd_right hpdvd _,
    ((natDegree_C_mul_le _ _).trans_lt hpdeg).trans_le hdd, ?_, ?_⟩, ?_⟩
  · refine (hl1C _ _).trans ?_
    rw [hmn]
    have := Grid.l1_nonneg p
    nlinarith
  · rw [aeval_C_mul_clm, norm_smul, hmn, inv_mul_le_iff₀ hm0, mul_one]
    exact le_max_right _ _
  · have := norm_sub_le_norm_sub_add_norm_sub (aeval S (C ((m⁻¹ : ℝ) : ℂ) * p)) (aeval S p) Y
    linarith

namespace HoldsL

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {α : ℝ} {t : K →L[ℂ] K} {e : K} {d : ℕ} {S : E →L[ℂ] E} {v : E} {d' : ℕ} {J : K →ₗᵢ[ℂ] E}
  {q : ℂ[X]} {c : ℕ}

omit [CompleteSpace K] [CompleteSpace E] in
/-- "Since `J` is an isometry, `dim E ≥ d`." -/
theorem dim_le (hK : IsBlock t e d) (hE : IsBlock S v d') (J : K →ₗᵢ[ℂ] E) : d ≤ d' := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE.2.1]; exact hE.1)
  rw [← hK.2.1, ← hE.2.1]
  exact LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective

/-- **Lemma 3.2** (`lem:testsconv`), tests across a conversion step. The paper's `θ ≤ 1` is not used. -/
theorem exists_test {ρ η : ℝ} (h : HoldsL α t d S J q c ρ η) (hK : IsBlock t e d)
    (hE : IsBlock S v d') (hρ : 1 < ρ) (hη : 0 < η) {θ : ℝ} {pp pm : ℂ[X]}
    (hpp : pp ∈ Tests t d θ) (hpm : pm ∈ Tests t d θ) :
    ∃ g ∈ Tests S d' θ, ‖aeval S g - (1 / 2 : ℂ) • (J.toContinuousLinearMap ∘L
      (aeval t pp + aeval t pm) ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap)‖ ≤
        2 * (ρ ^ d + η) * θ := by
  have hM : 0 ≤ ρ ^ d + η := by positivity
  obtain ⟨g, hg, hle⟩ := tests_conversion J.toContinuousLinearMap J.norm_toContinuousLinearMap_le
    (dim_le hK hE J) hM h.L2_diff hpp hpm
  refine ⟨g, hg, ?_⟩
  rwa [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-! ### Lemma 3.4 -/

/-- **Lemma 3.4** (`lem:convlevel`), a conversion step as a level of a tower: the assertions of (H1), (H3), of
the first sentence of (H4) and of (H6), with `(K_n,T_n) = (K,t)`, `(K_{n+1},T_{n+1}) = (E,S)`, `V_n = J`,
`W_n^+ = W_n^− = J^*`, `θ_n = θ_{n+1} = θ`, `ν_{n+1} = 6θ`. -/
theorem convlevel {τ η : ℝ} (h : HoldsL α t d S J q c (rhoPaper τ d) η) (hK : IsBlock t e d)
    (hE : IsBlock S v d') (hq : q.natDegree < d) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η)
    (hη1 : η ≤ 1) {θ : ℝ} (hθ0 : 0 < θ) (hc : c ≤ d') :
    -- `d_{n+1} ≥ max{d_n, c_n}`
    (d ≤ d' ∧ c ≤ d') ∧
    -- (H1)
    (∀ p : ℂ[X], p.natDegree ≤ d →
      ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p ∧
      ‖ContinuousLinearMap.adjoint (aeval S p) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval t p)‖ ≤ η * l1 p ∧
      ‖aeval S p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p) ∧
    -- (H3)
    ((∀ x : K, ContinuousLinearMap.adjoint J.toContinuousLinearMap (J x) = x) ∧
      ∀ x : E, (‖ContinuousLinearMap.adjoint J.toContinuousLinearMap x‖ ^ 2 +
        ‖ContinuousLinearMap.adjoint J.toContinuousLinearMap x‖ ^ 2) / 2 ≤ ‖x‖ ^ 2) ∧
    -- (H4), first sentence
    (∀ pp pm : ℂ[X], pp ∈ Tests t d θ → pm ∈ Tests t d θ → ∃ g ∈ Tests S d' θ,
      ‖aeval S g - (1 / 2 : ℂ) •
        (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint J.toContinuousLinearMap) ∘L
            aeval t pp ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap +
          ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint J.toContinuousLinearMap) ∘L
            aeval t pm ∘L ContinuousLinearMap.adjoint J.toContinuousLinearMap)‖ ≤ 6 * θ) ∧
    -- (H6)
    (‖aeval S (fPoly α ^ c) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L aeval t q‖ ≤ η ∧
      ‖ContinuousLinearMap.adjoint (aeval S (fPoly α ^ c)) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval t q)‖ ≤ η ∧
      ‖aeval S (fPoly α ^ c)‖ ≤ max ‖aeval t q‖ ((1 + τ) * l1 q) + η) := by
  have hρ1 : 1 < rhoPaper τ d := one_lt_rhoPaper hτ0 hK.1
  have hρd : rhoPaper τ d ^ d = 1 + τ := rhoPaper_pow hτ0 hK.1
  refine ⟨⟨dim_le hK hE J, hc⟩, fun p hp => ⟨h.L1_fwd p hp, h.L1_adj p hp, ?_⟩, ⟨?_, ?_⟩, ?_,
    h.L3_fwd, h.L3_adj, ?_⟩
  · have := h.L2_norm p hp
    rwa [hρd] at this
  · exact fun x => DFunLike.congr_fun J.adjoint_comp_self x
  · intro x
    have h1 : ‖ContinuousLinearMap.adjoint J.toContinuousLinearMap x‖ ≤ ‖x‖ := by
      have h2 : ‖ContinuousLinearMap.adjoint J.toContinuousLinearMap‖ ≤ 1 := by
        rw [LinearIsometryEquiv.norm_map]; exact J.norm_toContinuousLinearMap_le
      simpa using (ContinuousLinearMap.adjoint J.toContinuousLinearMap).le_of_opNorm_le h2 x
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  · intro pp pm hpp hpm
    obtain ⟨g, hg, hle⟩ := h.exists_test hK hE hρ1 hη0 hpp hpm
    refine ⟨g, hg, ?_⟩
    rw [ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_add,
      ← ContinuousLinearMap.add_comp]
    refine hle.trans ?_
    rw [hρd]
    nlinarith
  · refine h.L4.trans (add_le_add_left (max_le_max le_rfl ?_) _)
    refine mul_le_mul_of_nonneg_right ?_ (Grid.l1_nonneg q)
    rw [← hρd]
    exact pow_le_pow_right₀ hρ1.le hq.le

end HoldsL

end InvSubset
