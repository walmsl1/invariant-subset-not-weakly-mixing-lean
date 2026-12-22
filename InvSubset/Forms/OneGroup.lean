/-
InvSubset/Forms/OneGroup.lean — Lemma 5.2 (one group).

Paper labels: `lem:onegroup` (Lemma 5.2), `subsec:onegroup` (Section 5.2), `eq:Lambda-sep` (5.2).

Paper (`inverse_hyp.tex`), Section 5.2:

  "Lemma 5.2. Consider the grid with d rows of length P ≥ max{2d, d+2} and ℓ = 1, in which row 0
   has a copy head with isometry J and scale 1, and the row j, 1 ≤ j < d, has a recursion head of
   length d − j with polynomial cz (c ∈ ℂ) and head scale Γ; all gap scales equal γ, where
   0 < γ ≤ Γ ≤ 1. Let β be the row form with functional Λ_c, and put
     χ̄ = max{1,|c|}^{d−1} max_m |ψ_m|,   w̄ = max{κ, (1+|c|)/Γ, 1/γ}.
   Then:
   (i)  β(Ja, Jb) = β_K(a,b) for all a, b ∈ K.
   (ii) If φ_k is a coordinate outside the copy head and h_{r,b} is a chain vector with
        c̄(k) + b < P, then β(φ_k, h_{r,b}) = 0.
   (iii) The matrix of β is B = (Ψ ⊕ 0) + E, where Ψ is the matrix of β_K in the basis (x_k), placed
        on the copy head; the entries E_kl vanish unless k, l are not both in the copy head and
        c̄(k) + c̄(l) ≥ P; |E_kl| ≤ w̄χ̄/(γρ^{P−d+1}); and each row and each column of E has at most
        2d² nonzero entries. Consequently
          ‖β‖ ≤ ‖β_K‖ + 2d²w̄χ̄/(γρ^{P−d+1})."

  with (5.2): "Λ_c(F) = ψ(F(cz, z)), so that χ_{rP+b} = c^r ψ_{r+b}".

Letters: the paper's coordinates `k, l` are `p, q` in Lean and in the comments below, and its constant
`w̄` is `oneΛ`.

Lean (see DEVIATIONS, Forms F3–F5):
* The grid is any `G : Grid K` with `G.IsOneGroup U cf Γ γ` (the shape above; `P = G.c`, `c = cf`);
  `J = G.J 0 U`. `β_K = hankelForm G.isBlock ψ`, and `oneLam cf ψ r b = cf^r ψ_{r+b}` (`ψ` truncated
  at `d`) is `Λ_c` on monomials.
* `max_m |ψ_m|` is any `Ψ` with `|ψ_m| ≤ Ψ` for `m < d`.
* (i) is `oneGroup_copy`; (ii) is `oneGroup_recur_vanish`, `oneGroup_gap_vanish`; (iii): the entry
  bound `oneGroup_entry_le` for every pair of coordinates not both in the copy head (this covers
  `E_kl`, since `E = B − (Ψ ⊕ 0)` agrees with `B` off the copy head), and the norm bound
  `oneGroup_formNorm_le` with the **crude count `dim E = dP`** in place of `2d²`.
-/
import InvSubset.Forms.CarryFree

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable (G : Grid K)

/-- **The one-group grid of Lemma 5.2** (row length `P = G.c`, coefficient `c = cf`). The condition
`P ≥ d + 2` is `G.c_ge` with `ℓ = 1`. -/
structure IsOneGroup (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (cf : ℂ) (Γ γ : ℝ) : Prop where
  rs_eq : G.rs = G.d
  ℓ_eq : G.ℓ = 1
  two_d_le : 2 * G.d ≤ G.c
  head_zero : G.head 0 = .copy U 1
  head_rec : ∀ j, 1 ≤ j → j < G.d → G.head j = .recur (G.d - j) (C cf * X) Γ
  gap_eq : ∀ r < G.rs, G.γ r = γ
  γ_pos : 0 < γ
  γ_le : γ ≤ Γ
  Γ_le : Γ ≤ 1

/-- `Λ_c(X^R z^b) = c^R ψ_{R+b}` (5.2), with `ψ` truncated at `d`. -/
def oneLam (cf : ℂ) (ψ : ℕ → ℂ) (R b : ℕ) : ℂ := cf ^ R * truncSymbol G.d ψ (R + b)

variable {G} {U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)} {cf : ℂ} {Γ γ : ℝ}

lemma IsOneGroup.lamVanishes (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) :
    G.LamVanishes (G.oneLam cf ψ) := by
  intro R b hR
  rw [oneLam, truncSymbol_of_le _ (by rw [h.rs_eq] at hR; omega), mul_zero]

lemma IsOneGroup.rs_pos (h : G.IsOneGroup U cf Γ γ) : 0 < G.rs := by
  have := G.d_pos; rw [h.rs_eq]; omega

lemma IsOneGroup.n_zero (h : G.IsOneGroup U cf Γ γ) : G.n 0 = G.d := G.n_copy h.head_zero

lemma IsOneGroup.n_rec (h : G.IsOneGroup U cf Γ γ) {j : ℕ} (hj : 1 ≤ j) (hjd : j < G.d) :
    G.n j = G.d - j := G.n_recur (h.head_rec j hj hjd)

lemma IsOneGroup.Γ_pos (h : G.IsOneGroup U cf Γ γ) : 0 < Γ := h.γ_pos.trans_le h.γ_le

lemma coeff_C_mul_X_sum (cf : ℂ) :
    ∑ j ∈ Finset.range (1 + 1), ‖(C cf * X : ℂ[X]).coeff j‖ = ‖cf‖ := by
  simp [Finset.sum_range_succ, coeff_C_mul]

/-! ### (i) The copy head -/

/-- **Lemma 5.2(i)**: `β(Ja, Jb) = β_K(a, b)`. -/
theorem oneGroup_copy (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) (a b : K) :
    G.rowFormLam (G.oneLam cf ψ) (G.J 0 U a) (G.J 0 U b) = hankelForm G.isBlock ψ a b := by
  have key : (G.rowFormLam (G.oneLam cf ψ)).compl₁₂ (G.J 0 U : K →ₗ[ℂ] G.E)
      (G.J 0 U : K →ₗ[ℂ] G.E) = hankelForm G.isBlock ψ := by
    refine LinearMap.ext_basis G.isBlock.powBasis G.isBlock.powBasis fun i j => ?_
    simp only [LinearMap.compl₁₂_apply, IsBlock.powBasis_apply, ContinuousLinearMap.coe_coe]
    rw [G.J_copy_eq h.rs_pos h.head_zero i.2, G.J_copy_eq h.rs_pos h.head_zero j.2,
      hankelForm_apply_pow]
    simp only [Complex.ofReal_one, inv_one, one_smul]
    have := h.two_d_le
    rw [G.carryFree (h.lamVanishes ψ) (by omega)]
    simp [oneLam]
  exact congrArg (fun f : K →ₗ[ℂ] K →ₗ[ℂ] ℂ => f a b) key

/-! ### (ii) Vanishing -/

/-- **Lemma 5.2(ii)**, recursion coordinates: for `1 ≤ j < d`, `i < d − j` (so `c̄ = i + 1`) and
`i + 1 + b < P`, `β(φ_{j,i}, h_{r,b}) = 0`. -/
theorem oneGroup_recur_vanish (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {j i : ℕ} (hj : 1 ≤ j)
    (hjd : j < G.d) (hi : i < G.d - j) (r : ℕ) {b : ℕ} (hb : i + 1 + b < G.c) :
    G.rowFormLam (G.oneLam cf ψ) (G.phi j i) (G.chain r b) = 0 := by
  have hjr : j < G.rs := h.rs_eq ▸ hjd
  rw [G.phi_recur_eq hjr (h.head_rec j hj hjd) hi, h.ℓ_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_C_mul, coeff_X_zero,
    coeff_X_one, mul_zero, mul_one, zero_smul, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  have hl := h.lamVanishes ψ
  rw [G.carryFree hl (by omega), G.carryFree hl (by omega), oneLam, oneLam,
    show j - 1 + r + (i + 1 + b) = j + r + (i + b) by omega,
    show j + r = (j - 1 + r) + 1 by omega, pow_succ]
  ring

/-- **Lemma 5.2(ii)**, gap coordinates: for a gap coordinate `φ_{j,i}` (`c̄ = i`) and `i + b < P`,
`β(φ_{j,i}, h_{r,b}) = 0`. -/
theorem oneGroup_gap_vanish (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {j i : ℕ} (hj : j < G.rs)
    (hn : G.n j ≤ i) (hic : i < G.c) (r : ℕ) {b : ℕ} (hb : i + b < G.c) :
    G.rowFormLam (G.oneLam cf ψ) (G.phi j i) (G.chain r b) = 0 := by
  have hjd : j < G.d := h.rs_eq ▸ hj
  have hd : G.d ≤ j + i := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [h.n_zero] at hn; omega
    · rw [h.n_rec hj1 hjd] at hn; omega
  rw [G.phi_gap_eq hj hn hic, map_smul, LinearMap.smul_apply, G.carryFree (h.lamVanishes ψ) hb,
    oneLam, truncSymbol_of_le _ (by omega), mul_zero, smul_zero]

/-! ### (iii) Entries and the norm -/

/-- `|β(h, h')| ≤ χ̄ = max{1,|c|}^{d−1} Ψ` for all chain vectors. -/
lemma oneGroup_chain_le (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {Ψ : ℝ}
    (hΨ : ∀ m < G.d, ‖ψ m‖ ≤ Ψ) (r i r' i' : ℕ) :
    ‖G.rowFormLam (G.oneLam cf ψ) (G.chain r i) (G.chain r' i')‖ ≤
      max 1 ‖cf‖ ^ (G.d - 1) * Ψ := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 G.d_pos)
  refine G.norm_rowFormLam_chain_le (h.lamVanishes ψ) (fun R b => ?_) r i r' i'
  rw [oneLam, norm_mul, norm_pow]
  by_cases hRb : R + b < G.d
  · rw [truncSymbol_of_lt _ hRb]
    refine mul_le_mul ?_ (hΨ _ hRb) (norm_nonneg _) (by positivity)
    calc ‖cf‖ ^ R ≤ max 1 ‖cf‖ ^ R := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ max 1 ‖cf‖ ^ (G.d - 1) := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  · rw [truncSymbol_of_le _ (by omega), norm_zero, mul_zero]; positivity

/-- The paper's `w̄ = max{κ, (1+|c|)/Γ, 1/γ}`. -/
def oneΛ (cf : ℂ) (Γ γ : ℝ) : ℝ := max G.isBlock.kappa (max ((1 + ‖cf‖) / Γ) (1 / γ))

/-- The entry bound `M = w̄ χ̄ / (γ ρ^{P−d+1})`. -/
def oneM (cf : ℂ) (Γ γ Ψ : ℝ) : ℝ :=
  G.oneΛ cf Γ γ * (max 1 ‖cf‖ ^ (G.d - 1) * Ψ) / (γ * G.ρ ^ (G.c - G.d + 1))

/-- Expansion of a non-gap coordinate: `c̄ ≤ d − 1`, `‖w‖₁ ≤ w̄`; plus the copy coordinate case. -/
lemma oneGroup_hasExp_nongap (h : G.IsOneGroup U cf Γ γ) {r i : ℕ} (hr : r < G.rs)
    (hi : i < G.n r) : G.HasExp (G.phi r i) (G.d - 1) (G.oneΛ cf Γ γ) := by
  have hrd : r < G.d := h.rs_eq ▸ hr
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · -- copy head: `φ_{0,i} = J v` with `‖v‖ = 1`
    rw [h.n_zero] at hi
    obtain ⟨v, hv⟩ := G.phi_eq_J (r := 0) hi U
    have hv1 : ‖v‖ = 1 := by
      rw [← G.norm_J hr U v, hv, G.phi_of_lt hr (hi.trans G.d_lt_c)]; simp
    rw [← hv]
    refine (G.hasExp_copy hr h.head_zero v).mono le_rfl ?_
    rw [hv1, mul_one, inv_one, one_mul]; exact le_max_left _ _
  · rw [h.n_rec hr1 hrd] at hi
    refine (G.hasExp_recur hr (h.head_rec r hr1 hrd) hi).mono (by rw [h.ℓ_eq]; omega) ?_
    rw [h.ℓ_eq, coeff_C_mul_X_sum, inv_mul_eq_div]
    exact (le_max_left _ _).trans (le_max_right _ _)

/-- The gap scale bound `(γ ρ^a)^{-1} ≤ (γ ρ^{P−d+1})^{-1}` for `a ≥ P − d + 1`. -/
lemma oneGroup_gap_scale (h : G.IsOneGroup U cf Γ γ) {a : ℕ} (ha : G.c - G.d + 1 ≤ a) :
    (γ * G.ρ ^ a)⁻¹ ≤ (γ * G.ρ ^ (G.c - G.d + 1))⁻¹ := by
  have hρ := G.one_lt_ρ
  have hγ := h.γ_pos
  gcongr
  · exact hρ.le

/-- Recursion coordinate against anything outside a large gap, or a gap coordinate: the core case
analysis of Lemma 5.2(iii), with the first coordinate outside the copy head. -/
lemma oneGroup_entry_le_of_not_copy (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {Ψ : ℝ}
    (hΨ : ∀ m < G.d, ‖ψ m‖ ≤ Ψ) (p q : Fin G.rs × Fin G.c) (hp : ¬ ((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d)) :
    ‖G.rowFormLam (G.oneLam cf ψ) (G.phi p.1 p.2) (G.phi q.1 q.2)‖ ≤ G.oneM cf Γ γ Ψ := by
  set β := G.rowFormLam (G.oneLam cf ψ)
  set χb := max 1 ‖cf‖ ^ (G.d - 1) * Ψ
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 G.d_pos)
  have hχ0 : 0 ≤ χb := by positivity
  have hχ := oneGroup_chain_le h ψ hΨ
  have hΛγ : γ⁻¹ ≤ G.oneΛ cf Γ γ := by
    rw [inv_eq_one_div]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hΛ0 : 0 ≤ G.oneΛ cf Γ γ := (inv_nonneg.2 h.γ_pos.le).trans hΛγ
  have hM : G.oneM cf Γ γ Ψ = G.oneΛ cf Γ γ * (γ * G.ρ ^ (G.c - G.d + 1))⁻¹ * χb := by
    rw [oneM, div_eq_mul_inv]; ring
  have hM0 : 0 ≤ G.oneM cf Γ γ Ψ := by
    rw [hM]; have := h.γ_pos; have := G.one_lt_ρ; positivity
  have h2d := h.two_d_le
  have hdpos := G.d_pos
  obtain ⟨⟨j, hj⟩, ⟨i, hic⟩⟩ := p
  obtain ⟨⟨j', hj'⟩, ⟨i', hic'⟩⟩ := q
  simp only at hp ⊢
  have hjd : j < G.d := h.rs_eq ▸ hj
  -- expansion of `q`
  have hq : (i' < G.n j' ∧ G.HasExp (G.phi j' i') (G.d - 1) (G.oneΛ cf Γ γ)) ∨
      (G.n j' ≤ i' ∧ G.HasExp (G.phi j' i') i' (γ * G.ρ ^ i')⁻¹) := by
    by_cases hq : i' < G.n j'
    · exact Or.inl ⟨hq, oneGroup_hasExp_nongap h hj' hq⟩
    · push Not at hq
      have := G.hasExp_gap hj' hq hic'
      rw [h.gap_eq j' hj'] at this
      exact Or.inr ⟨hq, this⟩
  by_cases hpg : G.n j ≤ i
  · -- `p` is a gap coordinate in column `i`
    have hpe := G.hasExp_gap hj hpg hic
    rw [h.gap_eq j hj] at hpe
    rcases hq with ⟨-, hqe⟩ | ⟨hqg, hqe⟩
    · by_cases hsmall : i + (G.d - 1) < G.c
      · rw [hqe.apply_eq_zero β _ fun r b hb => oneGroup_gap_vanish h ψ hj hpg hic r (by omega),
          norm_zero]; exact hM0
      · refine (hpe.norm_apply_le β hχ0 hχ hqe).trans ?_
        rw [hM]
        refine mul_le_mul_of_nonneg_right ?_ hχ0
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (oneGroup_gap_scale h (by omega)) hΛ0
    · by_cases hsmall : i + i' < G.c
      · rw [hqe.apply_eq_zero β _ fun r b hb => oneGroup_gap_vanish h ψ hj hpg hic r (by omega),
          norm_zero]; exact hM0
      · refine (hpe.norm_apply_le β hχ0 hχ hqe).trans ?_
        rw [hM]
        refine mul_le_mul_of_nonneg_right ?_ hχ0
        have hρ := G.one_lt_ρ
        have hγ := h.γ_pos
        have e : (γ * G.ρ ^ i)⁻¹ * (γ * G.ρ ^ i')⁻¹ = γ⁻¹ * (γ * G.ρ ^ (i + i'))⁻¹ := by
          rw [pow_add]; field_simp
        rw [e]
        exact mul_le_mul hΛγ (oneGroup_gap_scale h (by omega)) (by positivity) hΛ0
  · -- `p` is a recursion coordinate (row `j ≥ 1`, column `i < d − j`)
    push Not at hpg
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [h.n_zero] at hpg; exact absurd ⟨rfl, hpg⟩ hp
      · exact h1
    have hpi : i < G.d - j := by rw [← h.n_rec hj1 hjd]; exact hpg
    have hpe := oneGroup_hasExp_nongap h hj hpg
    rcases hq with ⟨-, hqe⟩ | ⟨hqg, hqe⟩
    · rw [hqe.apply_eq_zero β _ fun r b hb =>
        oneGroup_recur_vanish h ψ hj1 hjd hpi r (by omega), norm_zero]; exact hM0
    · by_cases hsmall : i + 1 + i' < G.c
      · rw [hqe.apply_eq_zero β _ fun r b hb =>
          oneGroup_recur_vanish h ψ hj1 hjd hpi r (by omega), norm_zero]; exact hM0
      · refine (hpe.norm_apply_le β hχ0 hχ hqe).trans ?_
        rw [hM]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (oneGroup_gap_scale h (by omega)) hΛ0) hχ0

/-- **Lemma 5.2(iii)**, entry bound: for coordinates `p, q` not both in the copy head,
`|B_pq| ≤ w̄ χ̄ / (γ ρ^{P−d+1})`. -/
theorem oneGroup_entry_le (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {Ψ : ℝ}
    (hΨ : ∀ m < G.d, ‖ψ m‖ ≤ Ψ) (p q : Fin G.rs × Fin G.c)
    (hpq : ¬ (((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d) ∧ ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) < G.d))) :
    ‖G.rowFormLam (G.oneLam cf ψ) (G.phi p.1 p.2) (G.phi q.1 q.2)‖ ≤ G.oneM cf Γ γ Ψ := by
  by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d
  · rw [G.rowFormLam_symm]
    exact oneGroup_entry_le_of_not_copy h ψ hΨ q p fun hq => hpq ⟨hp, hq⟩
  · exact oneGroup_entry_le_of_not_copy h ψ hΨ p q hp

end Grid

/-! ### The norm bound: splitting off the copy head -/

section Split

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The form `(x, y) ↦ β_K(J^* x, J^* y)`. -/
def pullForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (J : K →L[ℂ] E) : E →ₗ[ℂ] E →ₗ[ℂ] ℂ :=
  βK.compl₁₂ (ContinuousLinearMap.adjoint J : E →ₗ[ℂ] K) (ContinuousLinearMap.adjoint J : E →ₗ[ℂ] K)

lemma formNorm_pullForm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (J : K →L[ℂ] E) (hJ : ‖J‖ ≤ 1) :
    formNorm (pullForm βK J) ≤ formNorm βK := by
  refine formNorm_le_of_bound _ (formNorm_nonneg _) fun x y => ?_
  have hJ' : ‖ContinuousLinearMap.adjoint J‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hJ
  have hx : ‖ContinuousLinearMap.adjoint J x‖ ≤ ‖x‖ :=
    ((ContinuousLinearMap.adjoint J).le_opNorm x).trans (by nlinarith [norm_nonneg x])
  have hy : ‖ContinuousLinearMap.adjoint J y‖ ≤ ‖y‖ :=
    ((ContinuousLinearMap.adjoint J).le_opNorm y).trans (by nlinarith [norm_nonneg y])
  refine (norm_apply_le_formNorm βK _ _).trans ?_
  have := formNorm_nonneg βK
  calc formNorm βK * ‖ContinuousLinearMap.adjoint J x‖ * ‖ContinuousLinearMap.adjoint J y‖
      ≤ formNorm βK * ‖x‖ * ‖y‖ := by gcongr

end Split

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable {G : Grid K}

/-- Splitting lemma: if `β(J_0 a, J_0 b) = β_K(a,b)` on the copy head of row `0` and every entry
`β(φ_p, φ_q)` with `p, q` not both in that head is at most `M`, then
`‖β‖ ≤ ‖β_K‖ + dim E · M` (crude count; DEVIATIONS, Forms F4). -/
theorem formNorm_le_of_copy_entries (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (hrs : 0 < G.rs)
    (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hcopy : ∀ a b, β (G.J 0 U a) (G.J 0 U b) = βK a b)
    (hent : ∀ p q : Fin G.rs × Fin G.c,
      ¬ (((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d) ∧ ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) < G.d)) →
      ‖β (G.phi p.1 p.2) (G.phi q.1 q.2)‖ ≤ M) :
    formNorm β ≤ formNorm βK + (G.rs * G.c : ℕ) * M := by
  have hsplit : β = pullForm βK (G.J 0 U) + (β - pullForm βK (G.J 0 U)) := by abel
  rw [hsplit]
  refine (formNorm_add_le _ _).trans
    (add_le_add (formNorm_pullForm_le βK (G.J 0 U) (G.opNorm_J_le hrs U)) ?_)
  set φ := EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ
  have hφ : ∀ p, φ p = G.phi p.1 p.2 := fun p => by rw [G.phi_fin p]; simp [φ]
  have hcard : Fintype.card (Fin G.rs × Fin G.c) = G.rs * G.c := by simp
  refine (formNorm_le_card_mul φ _ (N := G.rs * G.c) hM0 (fun p q => ?_) (fun p => ?_)
    (fun q => ?_))
  · rw [hφ, hφ, LinearMap.sub_apply, LinearMap.sub_apply]
    by_cases hpq : ((p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d) ∧ ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) < G.d)
    · obtain ⟨v, hv⟩ := G.phi_eq_J (r := 0) hpq.1.2 U
      obtain ⟨w, hw⟩ := G.phi_eq_J (r := 0) hpq.2.2 U
      rw [show (p.1 : ℕ) = 0 from hpq.1.1, show (q.1 : ℕ) = 0 from hpq.2.1, ← hv, ← hw]
      simp only [pullForm, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe,
        G.adjoint_J_J hrs, hcopy, sub_self, norm_zero]
      exact hM0
    · have hz : pullForm βK (G.J 0 U) (G.phi p.1 p.2) (G.phi q.1 q.2) = 0 := by
        simp only [pullForm, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]
        by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) < G.d
        · have hq : ¬ ((q.1 : ℕ) = 0 ∧ (q.2 : ℕ) < G.d) := fun hq => hpq ⟨hp, hq⟩
          rw [G.adjoint_J_phi (r := q.1) (i := q.2) (by omega) U, map_zero]
        · rw [G.adjoint_J_phi (r := p.1) (i := p.2) (by omega) U, map_zero, LinearMap.zero_apply]
      rw [hz, sub_zero]
      exact hent p q hpq
  · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])
  · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])

/-- **Lemma 5.2(iii)**, norm bound (crude count `dim E = dP` in place of `2d²`):
`‖β‖ ≤ ‖β_K‖ + dP · w̄ χ̄ / (γ ρ^{P−d+1})`. -/
theorem oneGroup_formNorm_le {U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)} {cf : ℂ} {Γ γ : ℝ}
    (h : G.IsOneGroup U cf Γ γ) (ψ : ℕ → ℂ) {Ψ : ℝ} (hΨ : ∀ m < G.d, ‖ψ m‖ ≤ Ψ) :
    formNorm (G.rowFormLam (G.oneLam cf ψ)) ≤
      formNorm (hankelForm G.isBlock ψ) + (G.rs * G.c : ℕ) * G.oneM cf Γ γ Ψ := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 G.d_pos)
  have hM0 : 0 ≤ G.oneM cf Γ γ Ψ := by
    have hΛ0 : 0 ≤ G.oneΛ cf Γ γ :=
      (div_nonneg zero_le_one h.γ_pos.le).trans ((le_max_right _ _).trans (le_max_right _ _))
    have := h.γ_pos; have := G.one_lt_ρ
    unfold oneM; positivity
  exact formNorm_le_of_copy_entries U h.rs_pos _ _ hM0 (oneGroup_copy h ψ)
    (oneGroup_entry_le h ψ hΨ)

end Grid

end InvSubset
