/-
InvSubset/IH/Appendix/Sanity.lean — the definitions of `StatementAppendix.lean` say what the paper says.

Paper labels: `def:multigroup` (Definition 4.3), `eq:gadget` (4.13), `eq:mg-u` (4.14),
`lem:multigroup` (Lemma 4.4), `sec:gadget` (Section 4), `app:bcnr` (Appendix A),
"Hankel forms on blocks" (Section 2.1).

These are checks, not part of the claim. They guard against a definition that is empty or that differs from
the grid of Section 4, which the development has as `Gadget.MGData.grid`.

* `Gadget.MGData.groupGrid`: the grid of Definition 4.3, as constructed in `InvSubset/Gadget/Multigroup.lean`,
  has the property `GroupGrid`; so the three equations (4.13) are those of that grid, for any number of groups.
* `exists_twoGroupGrid`: over every block there is a two-group grid with the scales of (B1).
* `Gadget.MGData.small_of_multigroup`, `long_of_multigroup`: the first and the third condition of (4.14), with the
  constants `C_1`, `M_0` of Lemma 4.4, imply the fields `small` and `long` of `SepLevel`.
* `SepLevel.κ_eq`: `Σ_i ‖ξ_i‖` in `SepLevel` is the constant `κ` of the block (Section 2.1).

What is not checked in Lean: that a tower with (H1)–(H5), (B1) and (B2) exists. That is the construction of
[BCNR, Section 5.b].
-/
import InvSubset.IH.Appendix.Basic
import InvSubset.Gadget.Multigroup

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

namespace Gadget.MGData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (M : MGData K)

/-- The coordinates of the grid, as an orthonormal basis indexed as in `GroupGrid`. -/
def coordBasis : OrthonormalBasis (Fin (M.NG * M.d) × Fin M.P) ℂ M.grid.E :=
  EuclideanSpace.basisFun (Fin M.grid.rs × Fin M.grid.c) ℂ

lemma coordVec_coordBasis (r i : ℕ) : coordVec M.coordBasis r i = M.grid.phi r i := by
  by_cases h : r < M.NG * M.d ∧ i < M.P
  · rw [coordVec, dite_eq_left h, M.grid.phi_of_lt h.1 h.2]
    exact EuclideanSpace.basisFun_apply _ _ _
  · rw [coordVec, dite_eq_right h, M.grid.phi_of_not h]

lemma chainVec_grid (r : ℕ) {i : ℕ} (hi : i < M.P) :
    chainVec M.grid.S (M.grid.chain 0 0) M.P r i = M.grid.chain r i :=
  M.grid.S_pow_chain_zero r i hi

/-- `J_g` as a linear isometry. -/
def Jli (g : Fin M.NG) : K →ₗᵢ[ℂ] M.grid.E where
  toLinearMap := (M.Jg g).toLinearMap
  norm_map' v := M.norm_Jg g.2 v

/-- **The grid of Definition 4.3 in Lean (`MGData.grid`) has the property `GroupGrid`**, for real
coefficients `c`. So `GroupGrid` is not empty, and its three equations are those of the grid that the
separation step of Section 4 uses. -/
def groupGrid (c : Fin M.NG → ℝ) (hc : ∀ g : Fin M.NG, M.cg g = (c g : ℂ)) :
    GroupGrid M.NG M.t M.e M.d M.grid.S (M.grid.chain 0 0) M.P M.ρ c (fun g => M.s g)
      (fun g => M.u * M.s g) (fun g => M.u ^ 2 * M.s g) where
  φ := M.coordBasis
  J := M.Jli
  range_J g := by
    simp only [coordVec_coordBasis]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show M.grid.place (g * M.d) (M.U g v) ∈ _
      erw [Grid.place_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨v, hv⟩ := M.grid.phi_eq_J (r := g * M.d) (i := i) i.2 (M.U g)
      exact ⟨v, hv⟩
  copy g i hi := by
    rw [M.chainVec_grid _ (by have := M.P_ge; omega), M.chain_copy g.2 hi]; rfl
  recur g j i hj hij := by
    have hP := M.P_ge
    rw [M.chainVec_grid _ (by omega), M.chainVec_grid _ (by omega), M.chain_recur g.2 hj hij, hc,
      coordVec_coordBasis]
  gap g j i hj hij hi := by
    rw [M.chainVec_grid _ hi, M.chain_gap g.2 hj hij hi, coordVec_coordBasis]
  pow_last := by
    rw [show M.grid.S ^ (M.NG * M.d * M.P) = 0 from M.grid.isBlock_S.2.2.1]; rfl

end Gadget.MGData

/-- **(B1) can be met at one level.** Over every block `(K, t, e)` with `‖e‖ = 1` there are a two-group grid
with the scales of (B1), for given `λ ≥ 2`, `u ∈ (0,1)`, `ρ > 1` and `P ≥ d+2`. -/
theorem exists_twoGroupGrid {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) {lam u ρ : ℝ}
    (hlam : 2 ≤ lam) (hu0 : 0 < u) (hu1 : u < 1) (hρ : 1 < ρ) {P : ℕ} (hP : d + 2 ≤ P) :
    ∃ M : Gadget.MGData K, M.t = t ∧ M.e = e ∧ M.d = d ∧ M.NG = 2 ∧ M.P = P ∧ M.ρ = ρ ∧
      M.u = u ∧ M.lam = lam ∧ IsBlock M.grid.S (M.grid.chain 0 0) (2 * d * P) ∧
      Nonempty (GroupGrid 2 t e d M.grid.S (M.grid.chain 0 0) P ρ
        ![-lam, lam] ![1, u ^ 3] ![u, u ^ 4] ![u ^ 2, u ^ 5]) := by
  let U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    ((stdOrthonormalBasis ℂ K).reindex (finCongr hb.2.1)).repr.toLinearIsometry
  let M : Gadget.MGData K :=
    { t := t, e := e, d := d, isBlock := hb, NG := 2, P := P, ρ := ρ, u := u, lam := lam
      U := fun _ => U
      cg := fun g => if g = 0 then ((-lam : ℝ) : ℂ) else ((lam : ℝ) : ℂ)
      s := fun g => if g = 0 then 1 else u ^ 3
      one_le_NG := by norm_num
      P_ge := hP
      one_lt_ρ := hρ
      u_pos := hu0
      u_lt_one := hu1
      two_le_lam := hlam
      cg_le := fun g _ => by
        have h0 : |lam| = lam := abs_of_nonneg (by linarith)
        split_ifs <;> simp [h0]
      s_zero := by simp
      s_pos := fun g _ => by split_ifs <;> positivity
      s_succ := fun g hg => by
        have : g = 0 := by omega
        subst this
        simp only [Nat.zero_add, one_ne_zero, ite_true, ite_false]
        exact le_of_eq (by ring) }
  refine ⟨M, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, M.grid.isBlock_S, ⟨?_⟩⟩
  have hG := M.groupGrid ![-lam, lam] (fun g => by fin_cases g <;> simp [M])
  have h1 : (fun g : Fin M.NG => M.s g) = ![1, u ^ 3] := by funext g; fin_cases g <;> simp [M]
  have h2 : (fun g : Fin M.NG => M.u * M.s g) = ![u, u ^ 4] := by
    funext g; fin_cases g <;> simp [M]; ring
  have h3 : (fun g : Fin M.NG => M.u ^ 2 * M.s g) = ![u ^ 2, u ^ 5] := by
    funext g; fin_cases g <;> simp [M]; ring
  rw [h1, h2, h3] at hG
  exact hG

/-! ### The conditions (4.14) imply `small` and `long` -/

namespace Gadget.MGData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (M : MGData K)

/-- The first condition of (4.14) with `G = 2` implies the field `small`, because `κ ≤ C_1`. -/
lemma small_of_multigroup (hG : M.NG = 2) {τ η B : ℝ} (hτ : 0 ≤ τ)
    (hu : (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * M.C1 τ * M.u ≤ η / (2 * (M.d + 1) * B ^ 2)) :
    (4 * (M.d : ℝ) - 1) * M.isBlock.kappa * M.u ≤ η / (2 * (M.d + 1) * B ^ 2) := by
  have hd : (1 : ℝ) ≤ M.d := by exact_mod_cast M.d_pos
  have hκ : M.isBlock.kappa ≤ M.C1 τ := by
    have h1 : (1 + τ) * M.isBlock.kappa ≤ M.C1 τ := le_max_left _ _
    nlinarith [M.isBlock.kappa_nonneg]
  have h2 : (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) = 4 * (M.d : ℝ) - 1 := by rw [hG]; push_cast; ring
  rw [h2] at hu
  refine le_trans ?_ hu
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by linarith)) M.u_pos.le

/-- The third condition of (4.14) implies the field `long`, because `M_0 ≥ 1`. -/
lemma long_of_multigroup (hM0 : M.M0 ≤ M.u ^ 6 * M.ρ ^ (M.P - 1)) :
    1 ≤ M.u ^ 6 * M.ρ ^ (M.P - 1) := by
  refine le_trans ?_ hM0
  have h1 : 1 ≤ (1 + M.lam) ^ M.d := one_le_pow₀ (by linarith [M.two_le_lam])
  have h2 := M.kappa'_nonneg
  unfold M0
  nlinarith

end Gadget.MGData

/-- The functionals `ξ_i` of a `SepLevel` are the coordinate functionals of the cyclic basis, so
`Σ_i ‖ξ_i‖` is the constant `κ` of the block. -/
theorem SepLevel.κ_eq {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n) : L.κ = (𝔗.isBlock n).kappa := by
  rw [SepLevel.κ, IsBlock.kappa]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply ContinuousLinearMap.coe_injective
  refine (𝔗.isBlock n).powBasis.ext fun j => ?_
  rw [ContinuousLinearMap.coe_coe, IsBlock.powBasis_apply, L.ξ_apply]
  show _ = (𝔗.isBlock n).powBasis.repr ((𝔗.T n ^ (j : ℕ)) (𝔗.e n)) i
  rw [← IsBlock.powBasis_apply (𝔗.isBlock n) j, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

end InvSubset
