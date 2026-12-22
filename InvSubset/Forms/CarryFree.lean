/-
InvSubset/Forms/CarryFree.lean — row forms and the carry-free calculus: Lemma 5.1 and (5.1).

Paper labels: `lem:matrix` (Lemma 2.4), `lem:carryfree` (Lemma 5.1), `subsec:grids` (Section 4.1),
 `subsec:rowforms` (Section 5.1), `eq:rec` (4.1), `eq:expansions` (5.1).

Paper (`inverse_hyp.tex`), Section 5.1 "Row forms of a grid":

  "Consider a grid as in Section 4.1, with r_* rows of length c and chain basis (h_{r,i}). We
   identify h_{r,i} with the monomial X^r z^i, and for u = Σ u_{r,i} h_{r,i} ∈ E we write
   ũ = Σ u_{r,i} X^r z^i ∈ ℂ[X,z]. Let Λ be a linear functional on ℂ[X,z] with Λ(X^r F) = 0 for
   r ≥ r_* and every F ∈ ℂ[z]. The row form with functional Λ is the Hankel form with symbol
     χ_{rc+b} = Λ(X^r z^b)   (r ≥ 0, 0 ≤ b < c);
   note that χ_m = 0 for m ≥ r_* c = dim E, so it is balanced for S."

  "Lemma 5.1. Let β be the row form with functional Λ, and let u, v ∈ E. If the z-degrees a of ũ
   and a' of ṽ satisfy a + a' < c, then β(u,v) = Λ(ũṽ)."

  "By (4.1), the coordinates have the following polynomials [...]:
     (J_r x)~ = s_r^{-1} X^r x̂(z),  φ̃_{r,i} = Γ_r^{-1} X^{r-1} z^i (X − a_r(z)),
     φ̃_{r,i} = (γ_r ρ^i)^{-1} X^r z^i                                                      (5.1)
   for copy heads, recursion heads, and gaps respectively, where x̂(z) = Σ_{i<d} ξ_i(x) z^i. Their
   z-degrees are at most d−1, at most i+ℓ, and i; we write c̄(k) for the z-degree of the polynomial
   of the coordinate k. The coefficients of these polynomials are the expansion coefficients w_{ka}
   of the coordinates in the chain basis, and ‖w_k‖₁ ≤ κ s_r^{-1}, ‖w_k‖₁ ≤ Γ_r^{-1}(1 + |a_r|₁), and
   ‖w_k‖₁ = (γ_r ρ^i)^{-1} respectively."

Lean (see DEVIATIONS, Forms F1–F2):
* `rowForm χ` is `hankelForm` on the block `(E, S, h_{0,0})` (`Grid.isBlock_S`).
* A functional `Λ` on `ℂ[X,z]` is represented by its values on monomials, `lam R b = Λ(X^R z^b)`;
  `rowFormLam lam` is the row form with functional `Λ`. Lemma 5.1 is `carryFree` (monomials) and
  `carryFree_sum` (the bilinear expansion of `Λ(ũṽ)` for `u = Σ u_a h_a`, `v = Σ v_b h_b`).
* Chain expansions are `chainSum s x w = Σ_{a ∈ s} w_a h_{x a}`; (5.1) with its `ℓ¹` bounds is
  `phi_gap_chainSum`, `J_chainSum`, `phi_recur_chainSum` and `hasExp_gap`, `hasExp_copy`,
  `hasExp_recur`.
-/
import InvSubset.Grid.RowShift
import InvSubset.Blocks.Hankel
import InvSubset.Blocks.MatrixNorm

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable (G : Grid K)

/-! ### Row forms -/

/-- The Hankel form with symbol `χ` on the block `(E, S, h_{0,0})` of dimension `r_* c`. -/
def rowForm (χ : ℕ → ℂ) : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ := hankelForm G.isBlock_S χ

lemma rowForm_isBalanced (χ : ℕ → ℂ) : IsBalanced (G.rowForm χ) G.S :=
  hankelForm_isBalanced _ χ

lemma rowForm_symm (χ : ℕ → ℂ) (x y : G.E) : G.rowForm χ x y = G.rowForm χ y x :=
  (G.rowForm_isBalanced χ).symm_of_isBlock G.isBlock_S x y

/-- `β(h_{r,i}, h_{r',i'}) = χ_{(rc+i) + (r'c+i')}` (truncated at `dim E`). -/
lemma rowForm_chain (χ : ℕ → ℂ) (r i r' i' : ℕ) (hi : i < G.c) (hi' : i' < G.c) :
    G.rowForm χ (G.chain r i) (G.chain r' i') =
      truncSymbol (G.rs * G.c) χ ((r * G.c + i) + (r' * G.c + i')) := by
  rw [← G.S_pow_chain_zero r i hi, ← G.S_pow_chain_zero r' i' hi']
  exact hankelForm_apply_pow _ χ _ _

/-- The symbol `χ_{Rc+b} = lam R b` of the row form with functional `Λ`, `lam R b = Λ(X^R z^b)`. -/
def lamSymbol (lam : ℕ → ℕ → ℂ) (k : ℕ) : ℂ := lam (k / G.c) (k % G.c)

/-- `Λ(X^R F) = 0` for `R ≥ r_*`. -/
def LamVanishes (lam : ℕ → ℕ → ℂ) : Prop := ∀ R b, G.rs ≤ R → lam R b = 0

/-- **The row form with functional `Λ`** (`lam R b = Λ(X^R z^b)`). -/
def rowFormLam (lam : ℕ → ℕ → ℂ) : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ := G.rowForm (G.lamSymbol lam)

lemma rowFormLam_isBalanced (lam : ℕ → ℕ → ℂ) : IsBalanced (G.rowFormLam lam) G.S :=
  G.rowForm_isBalanced _

lemma rowFormLam_symm (lam : ℕ → ℕ → ℂ) (x y : G.E) :
    G.rowFormLam lam x y = G.rowFormLam lam y x :=
  G.rowForm_symm _ x y

/-- "`χ_m = 0` for `m ≥ r_* c`": the truncation in `hankelForm` changes nothing. -/
lemma truncSymbol_lamSymbol {lam : ℕ → ℕ → ℂ} (hlam : G.LamVanishes lam) (k : ℕ) :
    truncSymbol (G.rs * G.c) (G.lamSymbol lam) k = G.lamSymbol lam k := by
  unfold truncSymbol
  split_ifs with h
  · rfl
  · rw [lamSymbol, hlam]
    exact (Nat.le_div_iff_mul_le G.c_pos).2 (by omega)

lemma div_mod_of_lt {R b : ℕ} (hb : b < G.c) : (R * G.c + b) / G.c = R ∧ (R * G.c + b) % G.c = b := by
  rw [show R * G.c + b = b + R * G.c by ring, Nat.add_mul_div_right _ _ G.c_pos,
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, zero_add]
  exact ⟨rfl, rfl⟩

/-- Every value of the row form on two chain vectors is a value of `lam` (or `0`). -/
lemma rowFormLam_chain_mem {lam : ℕ → ℕ → ℂ} (hlam : G.LamVanishes lam) (r i r' i' : ℕ) :
    G.rowFormLam lam (G.chain r i) (G.chain r' i') = 0 ∨
      ∃ R b, G.rowFormLam lam (G.chain r i) (G.chain r' i') = lam R b := by
  by_cases hi : i < G.c
  · by_cases hi' : i' < G.c
    · right
      refine ⟨(r * G.c + i + (r' * G.c + i')) / G.c, (r * G.c + i + (r' * G.c + i')) % G.c, ?_⟩
      rw [rowFormLam, G.rowForm_chain _ r i r' i' hi hi', G.truncSymbol_lamSymbol hlam, lamSymbol]
    · left; rw [G.chain_of_c_le r' (by omega), map_zero]
  · left; rw [G.chain_of_c_le r (by omega), map_zero, LinearMap.zero_apply]

/-- A bound on `|lam|` bounds the row form on chain vectors. -/
lemma norm_rowFormLam_chain_le {lam : ℕ → ℕ → ℂ} (hlam : G.LamVanishes lam) {χb : ℝ}
    (hχ : ∀ R b, ‖lam R b‖ ≤ χb) (r i r' i' : ℕ) :
    ‖G.rowFormLam lam (G.chain r i) (G.chain r' i')‖ ≤ χb := by
  rcases G.rowFormLam_chain_mem hlam r i r' i' with h | ⟨R, b, h⟩
  · rw [h, norm_zero]; exact (norm_nonneg _).trans (hχ 0 0)
  · rw [h]; exact hχ R b

/-- **Lemma 5.1 (carry-free calculus)**, on monomials: if `i + i' < c`, then
`β(h_{r,i}, h_{r',i'}) = Λ(X^{r+r'} z^{i+i'})`. -/
theorem carryFree {lam : ℕ → ℕ → ℂ} (hlam : G.LamVanishes lam) {r i r' i' : ℕ}
    (h : i + i' < G.c) :
    G.rowFormLam lam (G.chain r i) (G.chain r' i') = lam (r + r') (i + i') := by
  rw [rowFormLam, G.rowForm_chain _ r i r' i' (by omega) (by omega), G.truncSymbol_lamSymbol hlam,
    lamSymbol, show r * G.c + i + (r' * G.c + i') = (r + r') * G.c + (i + i') by ring,
    (G.div_mod_of_lt h).1, (G.div_mod_of_lt h).2]

/-! ### Chain expansions -/

/-- `Σ_{a ∈ s} w_a h_{x a}`. -/
def chainSum {ι : Type*} (s : Finset ι) (x : ι → ℕ × ℕ) (w : ι → ℂ) : G.E :=
  ∑ a ∈ s, w a • G.chain (x a).1 (x a).2

lemma apply_chainSum_chainSum (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) {ι ι' : Type*} (s : Finset ι)
    (x : ι → ℕ × ℕ) (w : ι → ℂ) (s' : Finset ι') (x' : ι' → ℕ × ℕ) (w' : ι' → ℂ) :
    β (G.chainSum s x w) (G.chainSum s' x' w') =
      ∑ a ∈ s, ∑ b ∈ s', w a * w' b *
        β (G.chain (x a).1 (x a).2) (G.chain (x' b).1 (x' b).2) := by
  unfold chainSum
  rw [show β (∑ a ∈ s, w a • G.chain (x a).1 (x a).2) = ∑ a ∈ s, β (w a • G.chain (x a).1 (x a).2)
    from map_sum β _ s, LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Lemma 5.1 (carry-free calculus)**: for `u = Σ u_a h_{x a}` and `v = Σ v_b h_{x' b}` whose
`z`-degrees add up to less than `c`, `β(u,v) = Λ(ũṽ) = Σ_{a,b} u_a v_b Λ(X^{r_a + r_b} z^{i_a + i_b})`. -/
theorem carryFree_sum {lam : ℕ → ℕ → ℂ} (hlam : G.LamVanishes lam) {ι ι' : Type*}
    (s : Finset ι) (x : ι → ℕ × ℕ) (u : ι → ℂ) (s' : Finset ι') (x' : ι' → ℕ × ℕ) (v : ι' → ℂ)
    (h : ∀ a ∈ s, ∀ b ∈ s', (x a).2 + (x' b).2 < G.c) :
    G.rowFormLam lam (G.chainSum s x u) (G.chainSum s' x' v) =
      ∑ a ∈ s, ∑ b ∈ s', u a * v b * lam ((x a).1 + (x' b).1) ((x a).2 + (x' b).2) := by
  rw [apply_chainSum_chainSum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [G.carryFree hlam (h a ha b hb)]

/-- Lemma 2.4(c) for chain expansions: `|β(u, v)| ≤ ‖u‖₁ ‖v‖₁ χ̄`. -/
lemma norm_apply_chainSum_le (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) {χb : ℝ}
    (hχ : ∀ r i r' i', ‖β (G.chain r i) (G.chain r' i')‖ ≤ χb) {ι ι' : Type*} (s : Finset ι)
    (x : ι → ℕ × ℕ) (w : ι → ℂ) (s' : Finset ι') (x' : ι' → ℕ × ℕ) (w' : ι' → ℂ) :
    ‖β (G.chainSum s x w) (G.chainSum s' x' w')‖ ≤
      (∑ a ∈ s, ‖w a‖) * (∑ b ∈ s', ‖w' b‖) * χb := by
  rw [apply_chainSum_chainSum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hχ _ _ _ _) (by positivity)

/-- If `β(x, h_{x' b}) = 0` for every chain vector of the expansion of `v`, then `β(x, v) = 0`. -/
lemma apply_chainSum_eq_zero (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) (y : G.E) {ι : Type*} (s : Finset ι)
    (x : ι → ℕ × ℕ) (w : ι → ℂ) (h : ∀ b ∈ s, β y (G.chain (x b).1 (x b).2) = 0) :
    β y (G.chainSum s x w) = 0 := by
  simp only [chainSum, map_sum, map_smul]
  exact Finset.sum_eq_zero fun b hb => by rw [h b hb, smul_zero]

/-! ### The expansions (5.1) -/

/-- Gap: `φ_{r,i} = (γ_r ρ^i)^{-1} h_{r,i}`. -/
lemma phi_gap_chainSum {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i < G.c) :
    G.phi r i = G.chainSum ({()} : Finset Unit) (fun _ => (r, i))
      (fun _ => (((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹) := by
  simp [chainSum, G.phi_gap_eq hr hn hi]

lemma l1w_gap (r i : ℕ) (hr : r < G.rs) :
    ∑ _a ∈ ({()} : Finset Unit), ‖(((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹‖ = (G.γ r * G.ρ ^ i)⁻¹ := by
  have h1 := G.γ_pos r hr
  have h2 : (0 : ℝ) < G.ρ := by linarith [G.one_lt_ρ]
  simp [norm_inv, Complex.norm_real, abs_of_pos h1, abs_of_pos h2, mul_comm]

/-- The coefficients `w_k = s^{-1} ξ_k(v)` of `J_r v` (`0` for `k ≥ d`). -/
def copyCoeff (s : ℝ) (v : K) (k : ℕ) : ℂ :=
  if h : k < G.d then (s : ℂ)⁻¹ * G.isBlock.powBasis.repr v ⟨k, h⟩ else 0

/-- Copy head: `J_r v = s^{-1} Σ_{k<d} ξ_k(v) h_{r,k}`. -/
lemma J_chainSum {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (v : K) :
    G.J r U v = G.chainSum (Finset.range G.d) (fun k => (r, k)) (G.copyCoeff s v) := by
  conv_lhs => rw [← G.isBlock.powBasis.sum_repr v]
  rw [map_sum, chainSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, IsBlock.powBasis_apply, G.J_copy_eq hr hh k.2, smul_smul, copyCoeff,
    dif_pos k.2, mul_comm]

lemma l1w_copy (s : ℝ) (hs : 0 < s) (v : K) :
    ∑ k ∈ Finset.range G.d, ‖G.copyCoeff s v k‖ ≤ s⁻¹ * (G.isBlock.kappa * ‖v‖) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ‖G.copyCoeff s v k‖)]
  have : ∀ k : Fin G.d, ‖G.copyCoeff s v k‖ = s⁻¹ * ‖G.isBlock.powBasis.repr v k‖ := by
    intro k
    rw [copyCoeff, dif_pos k.2, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  simp_rw [this, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (G.isBlock.sum_norm_repr_le_kappa v) (by positivity)

/-- Positions of the recursion expansion: `none ↦ (r,i)`, `some j ↦ (r-1, i+j)`. -/
def recPos (r i : ℕ) : Option ℕ → ℕ × ℕ
  | none => (r, i)
  | some j => (r - 1, i + j)

/-- Coefficients of the recursion expansion: `Γ^{-1}` and `-Γ^{-1} a_j`. -/
def recCoeff (a : ℂ[X]) (Γ : ℝ) : Option ℕ → ℂ
  | none => (Γ : ℂ)⁻¹
  | some j => -((Γ : ℂ)⁻¹ * a.coeff j)

/-- Recursion head: `φ_{r,i} = Γ^{-1}(h_{r,i} − Σ_j a_j h_{r-1,i+j})`. -/
lemma phi_recur_chainSum {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i < m) :
    G.phi r i = G.chainSum (Finset.range (G.ℓ + 1)).insertNone (recPos r i) (recCoeff a Γ) := by
  rw [G.phi_recur_eq hr hh hi]
  unfold chainSum
  rw [Finset.sum_insertNone]
  simp only [recPos, recCoeff, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [smul_add, smul_neg, Finset.smul_sum]
  simp only [smul_smul]

lemma l1w_recur (a : ℂ[X]) {Γ : ℝ} (hΓ : 0 < Γ) (ℓ : ℕ) :
    ∑ o ∈ (Finset.range (ℓ + 1)).insertNone, ‖recCoeff a Γ o‖ =
      Γ⁻¹ * (1 + ∑ j ∈ Finset.range (ℓ + 1), ‖a.coeff j‖) := by
  rw [Finset.sum_insertNone, mul_add, mul_one, Finset.mul_sum]
  simp only [recCoeff, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hΓ.le]

/-! ### Expansions with a column bound and an `ℓ¹` bound -/

/-- `x` has a chain expansion `Σ_o w_o h_{pos o}` with all columns `≤ col` and `Σ_o |w_o| ≤ L`
(the paper's "`z`-degree `c̄ ≤ col`" and "`‖w‖₁ ≤ L`"). -/
def HasExp (x : G.E) (col : ℕ) (L : ℝ) : Prop :=
  ∃ (s : Finset (Option ℕ)) (pos : Option ℕ → ℕ × ℕ) (w : Option ℕ → ℂ),
    x = G.chainSum s pos w ∧ (∀ o ∈ s, (pos o).2 ≤ col) ∧ ∑ o ∈ s, ‖w o‖ ≤ L

lemma HasExp.mono {G : Grid K} {x : G.E} {col col' : ℕ} {L L' : ℝ} (h : G.HasExp x col L)
    (hc : col ≤ col') (hL : L ≤ L') : G.HasExp x col' L' := by
  obtain ⟨s, pos, w, hx, hcol, hl⟩ := h
  exact ⟨s, pos, w, hx, fun o ho => (hcol o ho).trans hc, hl.trans hL⟩

lemma HasExp.l1_nonneg {G : Grid K} {x : G.E} {col : ℕ} {L : ℝ} (h : G.HasExp x col L) : 0 ≤ L := by
  obtain ⟨s, pos, w, -, -, hl⟩ := h
  exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hl

/-- Lemma 2.4(c) for expansions: `|β(x, y)| ≤ L L' χ̄`. -/
lemma HasExp.norm_apply_le {G : Grid K} (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) {χb : ℝ} (hχ0 : 0 ≤ χb)
    (hχ : ∀ r i r' i', ‖β (G.chain r i) (G.chain r' i')‖ ≤ χb) {x y : G.E} {col col' : ℕ}
    {L L' : ℝ} (hx : G.HasExp x col L) (hy : G.HasExp y col' L') : ‖β x y‖ ≤ L * L' * χb := by
  have hL0 := hx.l1_nonneg
  obtain ⟨s, pos, w, rfl, -, hl⟩ := hx
  obtain ⟨s', pos', w', rfl, -, hl'⟩ := hy
  refine (G.norm_apply_chainSum_le β hχ s pos w s' pos' w').trans ?_
  have h0' : 0 ≤ ∑ o ∈ s', ‖w' o‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hl hl' h0' hL0) hχ0

/-- Vanishing against every chain vector of the expansion of `y` gives `β(x, y) = 0`. -/
lemma HasExp.apply_eq_zero {G : Grid K} (β : G.E →ₗ[ℂ] G.E →ₗ[ℂ] ℂ) (x : G.E) {y : G.E}
    {col : ℕ} {L : ℝ} (hy : G.HasExp y col L) (h : ∀ r b, b ≤ col → β x (G.chain r b) = 0) :
    β x y = 0 := by
  obtain ⟨s, pos, w, rfl, hc, -⟩ := hy
  exact G.apply_chainSum_eq_zero β x s pos w fun o ho => h _ _ (hc o ho)

/-- (5.1), gaps: `c̄ = i`, `‖w‖₁ = (γ_r ρ^i)^{-1}`. -/
lemma hasExp_gap {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i < G.c) :
    G.HasExp (G.phi r i) i (G.γ r * G.ρ ^ i)⁻¹ := by
  refine ⟨{none}, fun _ => (r, i), fun _ => (((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹, ?_, by simp, ?_⟩
  · simp [chainSum, G.phi_gap_eq hr hn hi]
  · have h1 := G.γ_pos r hr
    have h2 : (0 : ℝ) < G.ρ := by linarith [G.one_lt_ρ]
    simp [norm_inv, Complex.norm_real, abs_of_pos h1, abs_of_pos h2, mul_comm]

/-- (5.1), copy heads: `c̄ ≤ d − 1`, `‖w‖₁ ≤ s^{-1} κ ‖v‖`. -/
lemma hasExp_copy {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (v : K) :
    G.HasExp (G.J r U v) (G.d - 1) (s⁻¹ * (G.isBlock.kappa * ‖v‖)) := by
  refine ⟨(Finset.range G.d).map Function.Embedding.some, fun o => (r, o.getD 0),
    fun o => G.copyCoeff s v (o.getD 0), ?_, ?_, ?_⟩
  · rw [G.J_chainSum hr hh v, chainSum, chainSum, Finset.sum_map]; rfl
  · intro o ho
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 ho
    simp only [Function.Embedding.some_apply, Option.getD_some]
    have := Finset.mem_range.1 hk; omega
  · rw [Finset.sum_map]
    exact G.l1w_copy s (G.copy_pos r hr U s hh) v

/-- (5.1), recursion heads: `c̄ ≤ i + ℓ`, `‖w‖₁ ≤ Γ^{-1}(1 + |a|₁)`. -/
lemma hasExp_recur {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i < m) :
    G.HasExp (G.phi r i) (i + G.ℓ) (Γ⁻¹ * (1 + ∑ j ∈ Finset.range (G.ℓ + 1), ‖a.coeff j‖)) := by
  refine ⟨_, recPos r i, recCoeff a Γ, G.phi_recur_chainSum hr hh hi, ?_, ?_⟩
  · intro o ho
    cases o with
    | none => simp [recPos]
    | some j =>
      have := Finset.mem_range.1 (Finset.mem_insertNone.1 ho j rfl)
      simp only [recPos]; omega
  · exact (l1w_recur a (G.recur_ok r hr m a Γ hh).2.2.2.2 G.ℓ).le

end Grid

end InvSubset
