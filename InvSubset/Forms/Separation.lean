/-
InvSubset/Forms/Separation.lean — Section 5.3, the row form of the separation grid `𝒢_ε`:
Lemma 5.3 (block structure), Lemma 5.4 (exact compatibility), Proposition 5.5.

Paper labels: `lem:matrix` (Lemma 2.4), `def:gadget` (Definition 4.5), `lem:onegroup` (Lemma 5.2),
 `lem:gadgetblocks` (Lemma 5.3), `lem:gadgetcompat` (Lemma 5.4),
 `prop:gadgetform` (Proposition 5.5), `subsec:gadgetform` (Section 5.3), `eq:gadget` (4.13),
 `eq:omega` (5.3).

Paper (`inverse_hyp.tex`), Section 5.3 "Three groups":

  "Let 𝒢_ε be as in Definition 4.5, with P ≥ 2d. For σ ∈ {−,+,0} let 𝒩_σ be the single group of
   Lemma 5.2 with (c,Γ,γ) = (c_σ,u,u²), built on the coordinates of group σ (that is, φ_{j,i} of
   𝒩_σ is φ_{r_σ+j,i}, where r_σ ∈ {0,d,2d} is the first row of group σ) with copy isometry J_σ,
   and let (ĥ^σ_b)_{b<dP} be its chain basis. Let χ^± be the symbols of the row forms of 𝒩_±, that
   is, χ^±_{rP+b} = (±λ)^r ψ_{r+b}, and define
     χ_m = χ^−_m (0 ≤ m < dP),  0 (dP ≤ m < 2dP),  s_+² χ^+_{m−2dP} (2dP ≤ m < 3dP).       (5.3)
   The row form of 𝒢_ε is the Hankel form β with symbol χ on (E,S,J_−e); it is balanced for S."

  "Lemma 5.3 (block structure). In the orthonormal coordinates of 𝒢_ε, ordered by groups, the
   matrix of β is
       B = ( B^−        s_+M_1   εM_2 )
           ( s_+M_1^⊤   B^+      0    )
           ( εM_2^⊤     0        0    ),
   where B^± is the matrix of the row form of 𝒩_±, and M_1, M_2 are matrices which do not depend
   on ε: (M_1)_{kl} = Σ_{a+b≥dP} ŵ^−_{ka} ŵ^+_{lb} χ^+_{a+b−dP} and
   (M_2)_{kl} = Σ_{a+b<dP} ŵ^−_{ka} ŵ^0_{lb} χ^+_{a+b}, with (ŵ^σ_{kb}) the expansion of the
   coordinate k in the chain basis of 𝒩_σ. Here s_+²/s_0 = ε."

  "Lemma 5.4 (exact compatibility). For all a, b ∈ K,
     β(J_±a, J_±b) = β_K(a,b),  β(J_−a, J_+b) = 0,  β(Va, Vb) = β_K(a,b),
     β(J_−a, J_0b) = ε β_K(a,b),  β(J_+a, J_0b) = β(J_0a, J_0b) = 0."

  "Proposition 5.5. With χ̄ = λ^{d−1} max_m |ψ_m| and w̄ = max{κ, (1+λ)/u, u^{−2}}, the row form of
   𝒢_ε satisfies
     ‖β‖ ≤ ‖β_K‖ + 2d²w̄χ̄/(u²ρ^{P−d+1}) + ε(u³+1) dP w̄²χ̄."

Letters: the paper's group index `σ` is `g` in Lean and in the comments below, its coordinates `k, l`
are `p, q`, its symbol `χ` of (5.3) is `omegaSym`, and its constant `w̄` is `sepΛ`.

Lean (see DEVIATIONS, Forms F10–F14):
* `Q : SepParams K` is `𝒢_ε` (`Gadget/Separation.lean`, groups `0, 1, 2` = `−, +, 0`); `P ≥ 2d` is a
  hypothesis.
* `Q.N g` is `𝒩_g`, a `Grid` on its own space `F = ℂ^{d × P}` (the same type for every `g`),
  with `IsOneGroup (U_g) (c_g) u u²` (`Q.N_isOneGroup`). "Built on the coordinates of group `g`" is
  the isometry `ι_g = Q.iota g : F → E`, `ι_g φ̂_{j,i} = φ_{gd+j,i}`, and the key identity of the
  proof of Lemma 5.3, `h_{gd+j,i} = s_g ι_g ĥ^g_{j,i}`, is `chain_eq_iota`.
* Lemma 5.3 is stated through the pulled-back forms `β(ι_g ·, ι_{g'} ·)` (`blockStructure`): they are
  the row forms of `𝒩_∓`, `s_+ m₁`, `ε m₂` and `0`, where `m₁ = Q.m1 ψ`, `m₂ = Q.m2 ψ` are bilinear
  forms on `F` given by their matrices in the chain bases of `𝒩_−, 𝒩_+` resp. `𝒩_−, 𝒩_0`; they are
  defined from `Q.N g`, which does not involve `ε` (`m1_eps_indep`, `m2_eps_indep`, by `rfl`). The
  matrix entries of the paper (`B_{kl} = β(φ_k, φ_l)`, `(M_1)_{kl}`, `(M_2)_{kl}`) are
  `blockStructure_entries`.
* Prop 5.5 (`sepForm_formNorm_le`) uses Lemma 5.2(iii) as proved in `Forms/OneGroup.lean` (crude
  count `dP` in place of `2d²`, DEVIATIONS Forms F4), and the Schur test with the paper's count `dP`
  for `M_1`, `M_2`.
-/
import InvSubset.Gadget.Separation
import InvSubset.Forms.OneGroup

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

/-! ### Re-indexing the rows of a `k`-group grid -/

lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k d : ℕ) :
    ∑ r ∈ Finset.range (k * d), f r = ∑ g ∈ Finset.range k, ∑ j ∈ Finset.range d, f (g * d + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `Σ_{q ∈ [3d] × [P]} F(q) = Σ_{g < 3} Σ_{a ∈ [d] × [P]} F(gd + a₁, a₂)`. -/
lemma sum_rows_three {M : Type*} [AddCommMonoid M] (d P : ℕ) (F : ℕ → ℕ → M) :
    ∑ q : Fin (3 * d) × Fin P, F q.1 q.2 =
      ∑ g ∈ Finset.range 3, ∑ a : Fin d × Fin P, F (g * d + a.1) a.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ i : Fin P, F r i), sum_range_mul_eq]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin P, F (g * d + j) i)]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

namespace SepParams

variable (Q : SepParams K)

/-! ### The one-group grids `𝒩_g` -/

/-- The space `F = ℂ^{d × P}` of each one-group grid `𝒩_g`. -/
abbrev F : Type := EuclideanSpace ℂ (Fin Q.d × Fin Q.P)

/-- The head of row `j` of `𝒩_g`: a copy head (isometry `U_g`, scale `1`) for `j = 0`, else a
recursion head of length `d − j` with polynomial `c_g z` and head scale `u`. -/
def headN (g j : ℕ) : Grid.Head K Q.d :=
  if j = 0 then .copy (Q.U g) 1 else .recur (Q.d - j) (C (Q.cg g) * X) Q.u

/-- **`𝒩_g`**: the single group of Lemma 5.2 with `(c, Γ, γ) = (c_g, u, u²)`, copy isometry `U_g`,
`d` rows of length `P`. Reducible, so that `(Q.N g).E` is `F` for every `g`. -/
@[reducible] def N (g : ℕ) : Grid K where
  t := Q.t
  e := Q.e
  d := Q.d
  isBlock := Q.isBlock
  rs := Q.d
  ℓ := 1
  c := Q.P
  ρ := Q.ρ
  γ := fun _ => Q.u ^ 2
  head := Q.headN g
  one_le_rs := Q.isBlock.1
  one_le_ℓ := le_rfl
  c_ge := Q.P_ge
  one_lt_ρ := Q.one_lt_ρ
  γ_pos := fun _ _ => pow_pos Q.u_pos 2
  head_zero := ⟨Q.U g, 1, by simp [headN]⟩
  copy_pos := fun r _ U s h => by
    unfold headN at h
    split_ifs at h
    cases h
    norm_num
  recur_ok := fun r hr n a Γ h => by
    unfold headN at h
    split_ifs at h with h0
    cases h
    refine ⟨by omega, by omega, by omega, (natDegree_C_mul_le _ _).trans (by simp), Q.u_pos⟩

@[simp] lemma N_t (g : ℕ) : (Q.N g).t = Q.t := rfl
@[simp] lemma N_e (g : ℕ) : (Q.N g).e = Q.e := rfl
@[simp] lemma N_d (g : ℕ) : (Q.N g).d = Q.d := rfl
@[simp] lemma N_rs (g : ℕ) : (Q.N g).rs = Q.d := rfl
@[simp] lemma N_ℓ (g : ℕ) : (Q.N g).ℓ = 1 := rfl
@[simp] lemma N_c (g : ℕ) : (Q.N g).c = Q.P := rfl
@[simp] lemma N_ρ (g : ℕ) : (Q.N g).ρ = Q.ρ := rfl
@[simp] lemma N_γ (g r : ℕ) : (Q.N g).γ r = Q.u ^ 2 := rfl
@[simp] lemma N_head (g r : ℕ) : (Q.N g).head r = Q.headN g r := rfl

lemma N_head_zero (g : ℕ) : (Q.N g).head 0 = .copy (Q.U g) 1 := by simp [headN]

lemma N_head_rec (g : ℕ) {j : ℕ} (hj : j ≠ 0) :
    (Q.N g).head j = .recur (Q.d - j) (C (Q.cg g) * X) Q.u := by simp [headN, hj]

/-- `𝒩_g` is the one-group grid of Lemma 5.2 with `(c, Γ, γ) = (c_g, u, u²)` (for `P ≥ 2d`). -/
theorem N_isOneGroup (hP : 2 * Q.d ≤ Q.P) (g : ℕ) :
    (Q.N g).IsOneGroup (Q.U g) (Q.cg g) Q.u (Q.u ^ 2) where
  rs_eq := rfl
  ℓ_eq := rfl
  two_d_le := hP
  head_zero := Q.N_head_zero g
  head_rec := fun j hj _ => Q.N_head_rec g (by omega)
  gap_eq := fun _ _ => rfl
  γ_pos := pow_pos Q.u_pos 2
  γ_le := by have := Q.u_pos; have := Q.u_lt_one; nlinarith
  Γ_le := Q.u_lt_one.le

lemma N_n (g : ℕ) {j : ℕ} (hj : j < Q.d) : (Q.N g).n j = Q.d - j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [(Q.N g).n_copy (Q.N_head_zero g)]; simp
  · rw [(Q.N g).n_recur (Q.N_head_rec g (by omega))]

/-! ### The isometries `ι_g : F → E` onto the coordinates of group `g` -/

/-- `ι_g φ̂_{j,i} = φ_{gd+j,i}`. -/
def iota (g : ℕ) : Q.F →L[ℂ] Q.E :=
  ∑ a : Fin Q.d × Fin Q.P, (EuclideanSpace.proj a).smulRight (Q.mg.grid.phi (g * Q.d + a.1) a.2)

lemma iota_apply (g : ℕ) (y : Q.F) :
    Q.iota g y = ∑ a : Fin Q.d × Fin Q.P, y a • Q.mg.grid.phi (g * Q.d + a.1) a.2 := by
  simp only [iota, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

/-- `ι_g φ̂_{j,i} = φ_{gd+j,i}` (`j < d`; both sides vanish for `i ≥ P`). -/
lemma iota_phi (g : ℕ) {j : ℕ} (hj : j < Q.d) (i : ℕ) :
    Q.iota g ((Q.N g).phi j i) = Q.mg.grid.phi (g * Q.d + j) i := by
  by_cases hi : i < Q.P
  · rw [(Q.N g).phi_of_lt (r := j) (i := i) hj hi, iota_apply,
      Finset.sum_eq_single ((⟨j, hj⟩, ⟨i, hi⟩) : Fin Q.d × Fin Q.P)]
    · simp
    · intro b _ hb
      rw [PiLp.single_apply, if_neg hb, zero_smul]
    · simp
  · rw [(Q.N g).phi_of_not (show ¬ (j < Q.d ∧ i < Q.P) by omega), map_zero,
      Q.mg.grid.phi_of_not (by simp only [MGData.grid_c, mg_P]; omega)]

/-- `ι_g J^{𝒩_g} = J_g`. -/
lemma iota_J (g : ℕ) (v : K) : Q.iota g ((Q.N g).J 0 (Q.U g) v) = Q.mg.Jg g v := by
  show Q.iota g ((Q.N g).place 0 (Q.U g v)) = Q.mg.grid.place (g * Q.d) (Q.U g v)
  rw [Grid.place_apply, map_sum]
  erw [Grid.place_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, iota_phi Q g Q.isBlock.1, add_zero]

/-- The coordinate map `π_g : E → F`, `(π_g x)_{j,i} = ⟪φ_{gd+j,i}, x⟫`. -/
def piG (g : ℕ) : Q.E →L[ℂ] Q.F :=
  ∑ a : Fin Q.d × Fin Q.P,
    (innerSL ℂ (Q.mg.grid.phi (g * Q.d + a.1) a.2)).smulRight (EuclideanSpace.single a (1 : ℂ))

lemma piG_apply_apply (g : ℕ) (x : Q.E) (a : Fin Q.d × Fin Q.P) :
    Q.piG g x a = ⟪Q.mg.grid.phi (g * Q.d + a.1) a.2, x⟫_ℂ := by
  simp only [piG, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- `x = Σ_g ι_g π_g x`. -/
theorem sum_iota_piG (x : Q.E) :
    ∑ g ∈ Finset.range 3, Q.iota g (Q.piG g x) = x := by
  have hx : x = ∑ q : Fin (3 * Q.d) × Fin Q.P,
      ⟪Q.mg.grid.phi q.1 q.2, x⟫_ℂ • Q.mg.grid.phi q.1 q.2 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin Q.mg.grid.rs × Fin Q.mg.grid.c) ℂ).sum_repr' x]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Q.mg.grid.phi_fin q]
    simp only [EuclideanSpace.basisFun_apply]
  conv_rhs => rw [hx]
  rw [sum_rows_three Q.d Q.P (fun r i => ⟪Q.mg.grid.phi r i, x⟫_ℂ • Q.mg.grid.phi r i)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [iota_apply]
  simp only [piG_apply_apply]

/-- `‖x‖² = Σ_g ‖π_g x‖²`. -/
theorem sum_norm_sq_piG (x : Q.E) :
    ∑ g ∈ Finset.range 3, ‖Q.piG g x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ q : Fin (3 * Q.d) × Fin Q.P, ‖x q‖ ^ 2 =
      ∑ q : Fin (3 * Q.d) × Fin Q.P, ‖⟪Q.mg.grid.phi q.1 q.2, x⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Q.mg.grid.inner_phi_left q.1.2 q.2.2]
    rfl
  erw [h1]
  rw [sum_rows_three Q.d Q.P (fun r i => ‖⟪Q.mg.grid.phi r i, x⟫_ℂ‖ ^ 2)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [piG_apply_apply]

/-! ### The key identity `h_{gd+j,i} = s_g ι_g ĥ^g_{j,i}` -/

/-- **The identity of the proof of Lemma 5.3**: comparing (4.13) with the recursion of `𝒩_g`, whose
scales are `1, u, u²`, induction along the rows gives `h_{gd+j,i} = s_g ι_g ĥ^g_{j,i}`. -/
theorem chain_eq_iota {g : ℕ} (hg : g < 3) :
    ∀ j < Q.d, ∀ i, Q.mg.grid.chain (g * Q.d + j) i = (Q.s g : ℂ) • Q.iota g ((Q.N g).chain j i) := by
  have hg' : g < Q.mg.NG := hg
  have hd := Q.isBlock.1
  intro j
  induction j with
  | zero =>
    intro _ i
    rw [add_zero]
    by_cases hi : i < Q.d
    · have h1 := Q.mg.chain_copy hg' hi
      rw [mg_d] at h1
      rw [h1, (Q.N g).chain_copy (by simp; omega) (Q.N_head_zero g) hi]
      simp only [Complex.ofReal_one, one_smul]
      rw [iota_J]; rfl
    · by_cases hiP : i < Q.P
      · have h1 := Q.mg.chain_gap hg' (j := 0) (i := i) (show 0 < Q.mg.d from hd)
          (show Q.mg.d ≤ i + 0 by simp; omega) (show i < Q.mg.P from hiP)
        simp only [mg_d, add_zero] at h1
        rw [h1, (Q.N g).chain_gap (by simp; omega) (by rw [Q.N_n g hd]; omega) hiP, Grid.gvec,
          map_smul, iota_phi Q g hd, add_zero, smul_smul]
        congr 1
        simp only [mg_ρ]
        show ((Q.u ^ 2 * Q.s g * Q.ρ ^ i : ℝ) : ℂ) = (Q.s g : ℂ) * ((Q.u ^ 2 * Q.ρ ^ i : ℝ) : ℂ)
        push_cast; ring
      · rw [Q.mg.grid.chain_of_c_le _ (by simp; omega), (Q.N g).chain_of_c_le _ (by simp; omega),
          map_zero, smul_zero]
  | succ j ih =>
    intro hj i
    by_cases hij : i + (j + 1) < Q.d
    · have h1 := Q.mg.chain_recur hg' (by omega) (show i + (j + 1) < Q.mg.d by simpa using hij)
      simp only [mg_d] at h1
      rw [h1, show g * Q.d + (j + 1) - 1 = g * Q.d + j by omega,
        ih (by omega) (i + 1),
        (Q.N g).chain_recur (by simp; omega) (Q.N_head_rec g (by omega)) (show i < Q.d - (j + 1) by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_C_mul,
        coeff_X_zero, coeff_X_one, mul_zero, mul_one, zero_smul, show j + 1 - 1 = j by omega,
        map_add, map_smul, iota_phi Q g hj, smul_add, smul_smul]
      congr 1
      · rw [mul_comm]; rfl
      · congr 1; simp only [mg_u, show Q.mg.s g = Q.s g from rfl]; push_cast; ring
    · by_cases hiP : i < Q.P
      · have h1 := Q.mg.chain_gap hg' (j := j + 1) (i := i) (show j + 1 < Q.mg.d from hj)
          (show Q.mg.d ≤ i + (j + 1) by simp; omega) (show i < Q.mg.P from hiP)
        simp only [mg_d] at h1
        rw [h1,
          (Q.N g).chain_gap (by simp; omega) (by rw [Q.N_n g hj]; omega) hiP, Grid.gvec,
          map_smul, iota_phi Q g hj, smul_smul]
        congr 1
        simp only [mg_ρ, mg_u, show Q.mg.s g = Q.s g from rfl]
        push_cast; ring
      · rw [Q.mg.grid.chain_of_c_le _ (by simp; omega), (Q.N g).chain_of_c_le _ (by simp; omega),
          map_zero, smul_zero]

/-- `ι_g ĥ^g_{j,i} = s_g^{-1} h_{gd+j,i}`. -/
lemma iota_chain {g : ℕ} (hg : g < 3) {j : ℕ} (hj : j < Q.d) (i : ℕ) :
    Q.iota g ((Q.N g).chain j i) = ((Q.s g : ℂ))⁻¹ • Q.mg.grid.chain (g * Q.d + j) i := by
  have hs : (Q.s g : ℂ) ≠ 0 := by exact_mod_cast (Q.mg.s_pos g hg).ne'
  rw [Q.chain_eq_iota hg j hj i, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-! ### The symbol `χ` of (5.3) and the row form of `𝒢_ε` -/

/-- `D = dP`, the dimension of each group. -/
abbrev Dg : ℕ := Q.d * Q.P

lemma P_pos : 0 < Q.P := by have := Q.P_ge; omega

lemma Dg_pos : 0 < Q.Dg := Nat.mul_pos Q.isBlock.1 Q.P_pos

/-- The symbol `χ^g` of the row form of `𝒩_g`: `χ^g_{rP+b} = c_g^r ψ_{r+b}` (with `ψ` truncated at
`d`). For `g = −, +` this is the paper's `χ^±_{rP+b} = (±λ)^r ψ_{r+b}`. -/
def chiS (g : ℕ) (ψ : ℕ → ℂ) : ℕ → ℂ := (Q.N g).lamSymbol ((Q.N g).oneLam (Q.cg g) ψ)

lemma chiS_apply (g : ℕ) (ψ : ℕ → ℂ) (k : ℕ) :
    Q.chiS g ψ k = Q.cg g ^ (k / Q.P) * truncSymbol Q.d ψ (k / Q.P + k % Q.P) := rfl

/-- `χ^g_m = 0` for `m ≥ dP`. -/
lemma chiS_eq_zero (g : ℕ) (ψ : ℕ → ℂ) {k : ℕ} (hk : Q.Dg ≤ k) : Q.chiS g ψ k = 0 := by
  have : Q.d ≤ k / Q.P := (Nat.le_div_iff_mul_le Q.P_pos).2 hk
  rw [chiS_apply, truncSymbol_of_le _ (by omega), mul_zero]

/-- `χ^g_m = ψ_m` (with `ψ` truncated at `d`) for `m < P`. -/
lemma chiS_of_lt_P (g : ℕ) (ψ : ℕ → ℂ) {k : ℕ} (hk : k < Q.P) :
    Q.chiS g ψ k = truncSymbol Q.d ψ k := by
  rw [chiS_apply, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, pow_zero, one_mul, zero_add]

/-- **The symbol (5.3)**: `χ_m = χ^−_m` for `m < dP`, `0` for `dP ≤ m < 2dP`, `s_+² χ^+_{m−2dP}` for
`m ≥ 2dP` (this is `0` for `m ≥ 3dP`). -/
def omegaSym (ψ : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m < Q.Dg then Q.chiS 0 ψ m
  else if m < 2 * Q.Dg then 0 else ((Q.s 1 : ℂ)) ^ 2 * Q.chiS 1 ψ (m - 2 * Q.Dg)

lemma omegaSym_lo (ψ : ℕ → ℂ) {m : ℕ} (h : m < Q.Dg) : Q.omegaSym ψ m = Q.chiS 0 ψ m := by
  simp [omegaSym, h]

lemma omegaSym_mid (ψ : ℕ → ℂ) {m : ℕ} (h1 : Q.Dg ≤ m) (h2 : m < 2 * Q.Dg) :
    Q.omegaSym ψ m = 0 := by
  simp [omegaSym, h2, not_lt.2 h1]

lemma omegaSym_hi (ψ : ℕ → ℂ) {m : ℕ} (h : 2 * Q.Dg ≤ m) :
    Q.omegaSym ψ m = ((Q.s 1 : ℂ)) ^ 2 * Q.chiS 1 ψ (m - 2 * Q.Dg) := by
  simp [omegaSym, not_lt.2 h, show ¬ m < Q.Dg by omega]

lemma omegaSym_eq_zero (ψ : ℕ → ℂ) {m : ℕ} (h : 3 * Q.Dg ≤ m) : Q.omegaSym ψ m = 0 := by
  rw [Q.omegaSym_hi ψ (by omega), Q.chiS_eq_zero 1 ψ (by omega), mul_zero]

/-- `J_− e = h_{0,0}`: the block `(E, S, J_−e)` of the paper is `Grid.isBlock_S`'s `(E, S, h_{0,0})`. -/
lemma chain_zero_zero : Q.mg.grid.chain 0 0 = Q.Jm Q.e := by
  have h := Q.mg.chain_copy (g := 0) (by norm_num) Q.isBlock.1
  simp only [zero_mul, pow_zero, ContinuousLinearMap.one_apply] at h
  rw [h, show Q.mg.s 0 = 1 from Q.mg.s_zero]; simp

/-- **The row form of `𝒢_ε`**: the Hankel form with symbol `χ` of (5.3) on `(E, S, J_−e)`. -/
def sepForm (ψ : ℕ → ℂ) : Q.E →ₗ[ℂ] Q.E →ₗ[ℂ] ℂ := Q.mg.grid.rowForm (Q.omegaSym ψ)

/-- The row form of `𝒢_ε` is balanced for `S`. -/
theorem sepForm_isBalanced (ψ : ℕ → ℂ) : IsBalanced (Q.sepForm ψ) Q.S :=
  Q.mg.grid.rowForm_isBalanced _

lemma sepForm_symm (ψ : ℕ → ℂ) (x y : Q.E) : Q.sepForm ψ x y = Q.sepForm ψ y x :=
  Q.mg.grid.rowForm_symm _ x y

/-- `β(h_{r,i}, h_{r',i'}) = χ_{(rP+i)+(r'P+i')}` (no truncation is needed: `χ` vanishes from `3dP`). -/
lemma sepForm_chain (ψ : ℕ → ℂ) (r i r' i' : ℕ) (hi : i < Q.P) (hi' : i' < Q.P) :
    Q.sepForm ψ (Q.mg.grid.chain r i) (Q.mg.grid.chain r' i') =
      Q.omegaSym ψ ((r * Q.P + i) + (r' * Q.P + i')) := by
  rw [sepForm, Q.mg.grid.rowForm_chain _ r i r' i' hi hi']
  unfold truncSymbol
  split_ifs with h
  · rfl
  · rw [Q.omegaSym_eq_zero ψ]
    simp only [MGData.grid_rs, MGData.grid_c, mg_NG, mg_d, mg_P] at h
    simp only [Dg]; nlinarith

/-- `β(ι_g ĥ^g_{j,i}, ι_{g'} ĥ^{g'}_{j',i'}) = s_g^{-1} s_{g'}^{-1} χ_{(g+g')dP + (jP+i) + (j'P+i')}`. -/
lemma pull_chain (ψ : ℕ → ℂ) {g g' : ℕ} (hg : g < 3) (hg' : g' < 3) {j j' : ℕ} (hj : j < Q.d)
    (hj' : j' < Q.d) {i i' : ℕ} (hi : i < Q.P) (hi' : i' < Q.P) :
    Q.sepForm ψ (Q.iota g ((Q.N g).chain j i)) (Q.iota g' ((Q.N g').chain j' i')) =
      ((Q.s g : ℂ))⁻¹ * ((Q.s g' : ℂ))⁻¹ *
        Q.omegaSym ψ ((g + g') * Q.Dg + ((j * Q.P + i) + (j' * Q.P + i'))) := by
  rw [Q.iota_chain hg hj, Q.iota_chain hg' hj', map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, Q.sepForm_chain ψ _ _ _ _ hi hi']
  rw [show (g * Q.d + j) * Q.P + i + ((g' * Q.d + j') * Q.P + i') =
    (g + g') * Q.Dg + ((j * Q.P + i) + (j' * Q.P + i')) by simp only [Dg]; ring]
  ring

/-- The linear index `a ↦ a₁ P + a₂` of a chain vector of `𝒩_g` is `< dP`. -/
lemma lin_lt (a : Fin Q.d × Fin Q.P) : (a.1 : ℕ) * Q.P + a.2 < Q.Dg := by
  have h1 := a.1.2; have h2 := a.2.2
  calc (a.1 : ℕ) * Q.P + a.2 < (a.1 : ℕ) * Q.P + Q.P := by omega
    _ = ((a.1 : ℕ) + 1) * Q.P := by ring
    _ ≤ Q.d * Q.P := Nat.mul_le_mul_right _ h1

lemma s_pos' {g : ℕ} (hg : g < 3) : 0 < Q.s g := Q.mg.s_pos g hg

/-- `s_+² / s_0 = ε`. -/
lemma s_one_sq_div_s_two : Q.s 1 ^ 2 / Q.s 2 = Q.ε := by
  rw [Q.s_one, Q.s_two]
  have := Q.ε_pos.ne'; have := Q.u_pos.ne'
  field_simp

/-! ### Lemma 5.3: block structure -/

/-- The linear index of a chain vector of `𝒩_g`. -/
def lin (a : Fin Q.d × Fin Q.P) : ℕ := (a.1 : ℕ) * Q.P + a.2

/-- **`M_1`** (as a bilinear form on `F`): its matrix in the chain bases of `𝒩_−` and `𝒩_+` is
`(a, b) ↦ χ^+_{a+b−dP}` if `a + b ≥ dP`, else `0`. -/
def m1 (ψ : ℕ → ℂ) : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ :=
  Matrix.toLinearMap₂ (Q.N 0).chainBasis (Q.N 1).chainBasis
    (Matrix.of fun a b => if Q.Dg ≤ Q.lin a + Q.lin b then Q.chiS 1 ψ (Q.lin a + Q.lin b - Q.Dg)
      else 0)

/-- **`M_2`** (as a bilinear form on `F`): its matrix in the chain bases of `𝒩_−` and `𝒩_0` is
`(a, b) ↦ χ^+_{a+b}` if `a + b < dP`, else `0`. -/
def m2 (ψ : ℕ → ℂ) : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ :=
  Matrix.toLinearMap₂ (Q.N 0).chainBasis (Q.N 2).chainBasis
    (Matrix.of fun a b => if Q.lin a + Q.lin b < Q.Dg then Q.chiS 1 ψ (Q.lin a + Q.lin b) else 0)

/-- `M_1` does not depend on `ε`. -/
theorem m1_eps_indep (ψ : ℕ → ℂ) (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    ({ Q with ε := ε', ε_pos := h0, ε_le_one := h1 } : SepParams K).m1 ψ = Q.m1 ψ := rfl

/-- `M_2` does not depend on `ε`. -/
theorem m2_eps_indep (ψ : ℕ → ℂ) (ε' : ℝ) (h0 : 0 < ε') (h1 : ε' ≤ 1) :
    ({ Q with ε := ε', ε_pos := h0, ε_le_one := h1 } : SepParams K).m2 ψ = Q.m2 ψ := rfl

/-- The row form of `𝒩_g`, `β^g`. -/
def betaN (g : ℕ) (ψ : ℕ → ℂ) : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ :=
  (Q.N g).rowFormLam ((Q.N g).oneLam (Q.cg g) ψ)

lemma betaN_chain (g : ℕ) (ψ : ℕ → ℂ) (a b : Fin Q.d × Fin Q.P) :
    Q.betaN g ψ ((Q.N g).chain a.1 a.2) ((Q.N g).chain b.1 b.2) =
      truncSymbol Q.Dg (Q.chiS g ψ) (Q.lin a + Q.lin b) :=
  (Q.N g).rowForm_chain _ a.1 a.2 b.1 b.2 a.2.2 b.2.2

/-- The pulled-back form `β(ι_g ·, ι_{g'} ·)` on `F`. -/
def pullForm' (ψ : ℕ → ℂ) (g g' : ℕ) : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ :=
  (Q.sepForm ψ).compl₁₂ (Q.iota g : Q.F →ₗ[ℂ] Q.E) (Q.iota g' : Q.F →ₗ[ℂ] Q.E)

@[simp] lemma pullForm'_apply (ψ : ℕ → ℂ) (g g' : ℕ) (x y : Q.F) :
    Q.pullForm' ψ g g' x y = Q.sepForm ψ (Q.iota g x) (Q.iota g' y) := rfl

lemma pullForm'_chain (ψ : ℕ → ℂ) {g g' : ℕ} (hg : g < 3) (hg' : g' < 3) (a b : Fin Q.d × Fin Q.P) :
    Q.pullForm' ψ g g' ((Q.N g).chainBasis a) ((Q.N g').chainBasis b) =
      ((Q.s g : ℂ))⁻¹ * ((Q.s g' : ℂ))⁻¹ * Q.omegaSym ψ ((g + g') * Q.Dg + (Q.lin a + Q.lin b)) := by
  rw [pullForm'_apply, Grid.chainBasis_apply, Grid.chainBasis_apply]
  exact Q.pull_chain ψ hg hg' a.1.2 b.1.2 a.2.2 b.2.2

/-- **Lemma 5.3 (block structure)**, in terms of the pulled-back forms `β(ι_g ·, ι_{g'} ·)`:
the blocks `(−,−)` and `(+,+)` are the row forms of `𝒩_−` and `𝒩_+`; the block `(−,+)` is
`s_+ M_1`; the block `(−,0)` is `ε M_2`; the blocks `(+,0)` and `(0,0)` vanish. (The blocks below the
diagonal follow by symmetry of `β`, `sepForm_symm`.) -/
theorem blockStructure (ψ : ℕ → ℂ) :
    Q.pullForm' ψ 0 0 = Q.betaN 0 ψ ∧ Q.pullForm' ψ 1 1 = Q.betaN 1 ψ ∧
    Q.pullForm' ψ 0 1 = ((Q.s 1 : ℝ) : ℂ) • Q.m1 ψ ∧ Q.pullForm' ψ 0 2 = (Q.ε : ℂ) • Q.m2 ψ ∧
    Q.pullForm' ψ 1 2 = 0 ∧ Q.pullForm' ψ 2 2 = 0 := by
  have hs1 : (Q.s 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.s_pos' (g := 1) (by norm_num)).ne'
  have hs2 : (Q.s 2 : ℂ) ≠ 0 := by exact_mod_cast (Q.s_pos' (g := 2) (by norm_num)).ne'
  have hs0 : (Q.s 0 : ℂ) = 1 := by rw [Q.s_zero']; simp
  have hε : (Q.ε : ℂ) = (Q.s 1 : ℂ) ^ 2 / (Q.s 2 : ℂ) := by
    rw [← Q.s_one_sq_div_s_two]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext_basis (Q.N 0).chainBasis (Q.N 0).chainBasis fun a b => ?_
    have ha := Q.lin_lt a; have hb := Q.lin_lt b
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), Grid.chainBasis_apply,
      Grid.chainBasis_apply, Q.betaN_chain, hs0, zero_add, zero_mul, zero_add]
    unfold lin at *
    by_cases h : (a.1 : ℕ) * Q.P + a.2 + ((b.1 : ℕ) * Q.P + b.2) < Q.Dg
    · rw [Q.omegaSym_lo ψ h, truncSymbol_of_lt _ h]; ring
    · rw [Q.omegaSym_mid ψ (by omega) (by omega), truncSymbol_of_le _ (by omega)]; ring
  · refine LinearMap.ext_basis (Q.N 1).chainBasis (Q.N 1).chainBasis fun a b => ?_
    have ha := Q.lin_lt a; have hb := Q.lin_lt b
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), Grid.chainBasis_apply,
      Grid.chainBasis_apply, Q.betaN_chain]
    unfold lin at *
    rw [Q.omegaSym_hi ψ (by omega)]
    by_cases h : (a.1 : ℕ) * Q.P + a.2 + ((b.1 : ℕ) * Q.P + b.2) < Q.Dg
    · rw [truncSymbol_of_lt _ h, show (1 + 1) * Q.Dg + ((a.1 : ℕ) * Q.P + a.2 +
        ((b.1 : ℕ) * Q.P + b.2)) - 2 * Q.Dg = (a.1 : ℕ) * Q.P + a.2 + ((b.1 : ℕ) * Q.P + b.2) by
          omega]
      field_simp
    · rw [truncSymbol_of_le _ (by omega), Q.chiS_eq_zero 1 ψ (by omega)]; ring
  · refine LinearMap.ext_basis (Q.N 0).chainBasis (Q.N 1).chainBasis fun a b => ?_
    have ha := Q.lin_lt a; have hb := Q.lin_lt b
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), LinearMap.smul_apply,
      LinearMap.smul_apply, m1, Matrix.toLinearMap₂_apply_basis, Matrix.of_apply, hs0, zero_add,
      one_mul, smul_eq_mul]
    by_cases h : Q.Dg ≤ Q.lin a + Q.lin b
    · rw [if_pos h, Q.omegaSym_hi ψ (by omega),
        show Q.Dg + (Q.lin a + Q.lin b) - 2 * Q.Dg = Q.lin a + Q.lin b - Q.Dg by omega]
      field_simp
    · rw [if_neg h, Q.omegaSym_mid ψ (by omega) (by omega)]; ring
  · refine LinearMap.ext_basis (Q.N 0).chainBasis (Q.N 2).chainBasis fun a b => ?_
    have ha := Q.lin_lt a; have hb := Q.lin_lt b
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), LinearMap.smul_apply,
      LinearMap.smul_apply, m2, Matrix.toLinearMap₂_apply_basis, Matrix.of_apply, hs0, zero_add,
      smul_eq_mul, Q.omegaSym_hi ψ (by omega), show 2 * Q.Dg + (Q.lin a + Q.lin b) - 2 * Q.Dg =
        Q.lin a + Q.lin b by omega]
    by_cases h : Q.lin a + Q.lin b < Q.Dg
    · rw [if_pos h, hε]; field_simp
    · rw [if_neg h, Q.chiS_eq_zero 1 ψ (by omega)]; ring
  · refine LinearMap.ext_basis (Q.N 1).chainBasis (Q.N 2).chainBasis fun a b => ?_
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), Q.omegaSym_eq_zero ψ (by omega)]
    simp
  · refine LinearMap.ext_basis (Q.N 2).chainBasis (Q.N 2).chainBasis fun a b => ?_
    rw [Q.pullForm'_chain ψ (by norm_num) (by norm_num), Q.omegaSym_eq_zero ψ (by omega)]
    simp

/-- The coordinates of group `g` are `φ_{gd+j,i} = ι_g φ̂_{j,i}`, and
`φ̂_{j,i} = Σ_b ŵ^g_{(j,i)b} ĥ^g_b` in the chain basis of `𝒩_g`. -/
lemma phi_eq_iota_sum {g j : ℕ} (hj : j < Q.d) (i : ℕ) :
    Q.mg.grid.phi (g * Q.d + j) i = Q.iota g (∑ b : Fin Q.d × Fin Q.P,
      (Q.N g).chainBasis.repr ((Q.N g).phi j i) b • (Q.N g).chainBasis b) := by
  rw [(Q.N g).chainBasis.sum_repr, Q.iota_phi g hj]

/-- **Lemma 5.3**, the matrix entries. Write `ŵ^g_{pb}` for the coefficients of `φ̂_p` in the chain
basis of `𝒩_g` (`p = (j,i)`, `φ_{gd+j,i} = ι_g φ̂_p`). Then `B^−_{pq} = β^−(φ̂_p, φ̂_q)`,
`B^+_{pq} = β^+(φ̂_p, φ̂_q)`, and the `(−,+)` and `(−,0)` blocks are `s_+ (M_1)_{pq}` and
`ε (M_2)_{pq}` with the paper's formulas; the `(+,0)` and `(0,0)` blocks vanish. -/
theorem blockStructure_entries (ψ : ℕ → ℂ) {j i j' i' : ℕ} (hj : j < Q.d) (hj' : j' < Q.d) :
    Q.sepForm ψ (Q.mg.grid.phi (0 * Q.d + j) i) (Q.mg.grid.phi (0 * Q.d + j') i') =
        Q.betaN 0 ψ ((Q.N 0).phi j i) ((Q.N 0).phi j' i') ∧
    Q.sepForm ψ (Q.mg.grid.phi (1 * Q.d + j) i) (Q.mg.grid.phi (1 * Q.d + j') i') =
        Q.betaN 1 ψ ((Q.N 1).phi j i) ((Q.N 1).phi j' i') ∧
    Q.sepForm ψ (Q.mg.grid.phi (0 * Q.d + j) i) (Q.mg.grid.phi (1 * Q.d + j') i') =
        ((Q.s 1 : ℝ) : ℂ) * ∑ a : Fin Q.d × Fin Q.P, ∑ b : Fin Q.d × Fin Q.P,
          (Q.N 0).chainBasis.repr ((Q.N 0).phi j i) a * (Q.N 1).chainBasis.repr ((Q.N 1).phi j' i') b *
            (if Q.Dg ≤ Q.lin a + Q.lin b then Q.chiS 1 ψ (Q.lin a + Q.lin b - Q.Dg) else 0) ∧
    Q.sepForm ψ (Q.mg.grid.phi (0 * Q.d + j) i) (Q.mg.grid.phi (2 * Q.d + j') i') =
        (Q.ε : ℂ) * ∑ a : Fin Q.d × Fin Q.P, ∑ b : Fin Q.d × Fin Q.P,
          (Q.N 0).chainBasis.repr ((Q.N 0).phi j i) a * (Q.N 2).chainBasis.repr ((Q.N 2).phi j' i') b *
            (if Q.lin a + Q.lin b < Q.Dg then Q.chiS 1 ψ (Q.lin a + Q.lin b) else 0) ∧
    Q.sepForm ψ (Q.mg.grid.phi (1 * Q.d + j) i) (Q.mg.grid.phi (2 * Q.d + j') i') = 0 ∧
    Q.sepForm ψ (Q.mg.grid.phi (2 * Q.d + j) i) (Q.mg.grid.phi (2 * Q.d + j') i') = 0 := by
  obtain ⟨h00, h11, h01, h02, h12, h22⟩ := Q.blockStructure ψ
  simp only [← Q.iota_phi _ hj, ← Q.iota_phi _ hj', ← pullForm'_apply, h00, h11, h01, h02, h12,
    h22, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, m1, m2,
    Matrix.toLinearMap₂_apply, Matrix.of_apply, mul_assoc, and_self]

/-! ### Lemma 5.4: exact compatibility -/

/-- `J_g t^i e = ι_g ĥ^g_{0,i}` (`i < d`). -/
lemma Jg_pow_eq_iota {g : ℕ} {i : ℕ} (hi : i < Q.d) :
    Q.mg.Jg g ((Q.t ^ i) Q.e) = Q.iota g ((Q.N g).chain 0 i) := by
  rw [(Q.N g).chain_copy (by simp; exact Q.isBlock.1) (Q.N_head_zero g) hi]
  simp only [Complex.ofReal_one, one_smul]
  rw [iota_J]

/-- `β(J_g t^i e, J_{g'} t^j e) = s_g^{-1} s_{g'}^{-1} χ_{(g+g')dP + i + j}` (`i, j < d`). -/
lemma sep_copy_pow (ψ : ℕ → ℂ) {g g' : ℕ} (hg : g < 3) (hg' : g' < 3) {i j : ℕ} (hi : i < Q.d)
    (hj : j < Q.d) :
    Q.sepForm ψ (Q.mg.Jg g ((Q.t ^ i) Q.e)) (Q.mg.Jg g' ((Q.t ^ j) Q.e)) =
      ((Q.s g : ℂ))⁻¹ * ((Q.s g' : ℂ))⁻¹ * Q.omegaSym ψ ((g + g') * Q.Dg + (i + j)) := by
  have hdP := Q.P_ge
  rw [Q.Jg_pow_eq_iota hi, Q.Jg_pow_eq_iota hj,
    Q.pull_chain ψ hg hg' Q.isBlock.1 Q.isBlock.1 (by omega) (by omega)]
  simp

/-- If `β(J_g t^i e, J_{g'} t^j e) = c ψ_{i+j}` (`ψ` truncated at `d`) for all `i, j < d`, then
`β(J_g a, J_{g'} b) = c β_K(a, b)`. -/
lemma sep_copy_of_pow (ψ : ℕ → ℂ) {g g' : ℕ} (c : ℂ)
    (h : ∀ i < Q.d, ∀ j < Q.d, Q.sepForm ψ (Q.mg.Jg g ((Q.t ^ i) Q.e)) (Q.mg.Jg g' ((Q.t ^ j) Q.e)) =
      c * truncSymbol Q.d ψ (i + j)) (a b : K) :
    Q.sepForm ψ (Q.mg.Jg g a) (Q.mg.Jg g' b) = c * hankelForm Q.isBlock ψ a b := by
  have key : (Q.sepForm ψ).compl₁₂ (Q.mg.Jg g : K →ₗ[ℂ] Q.E) (Q.mg.Jg g' : K →ₗ[ℂ] Q.E) =
      c • hankelForm Q.isBlock ψ := by
    refine LinearMap.ext_basis Q.isBlock.powBasis Q.isBlock.powBasis fun i j => ?_
    simp only [LinearMap.compl₁₂_apply, IsBlock.powBasis_apply, ContinuousLinearMap.coe_coe,
      LinearMap.smul_apply, smul_eq_mul, hankelForm_apply_pow]
    exact h i i.2 j j.2
  have := LinearMap.congr_fun₂ key a b
  simpa using this

/-- **Lemma 5.4 (exact compatibility)** (for `P ≥ 2d`): with `β_K` the Hankel form with symbol `ψ`,
`β(J_±a, J_±b) = β_K(a,b)`, `β(J_−a, J_+b) = 0`, `β(Va, Vb) = β_K(a,b)`, `β(J_−a, J_0b) = εβ_K(a,b)`,
`β(J_+a, J_0b) = β(J_0a, J_0b) = 0`. -/
theorem exactCompat (hP : 2 * Q.d ≤ Q.P) (ψ : ℕ → ℂ) (a b : K) :
    Q.sepForm ψ (Q.Jm a) (Q.Jm b) = hankelForm Q.isBlock ψ a b ∧
    Q.sepForm ψ (Q.Jp a) (Q.Jp b) = hankelForm Q.isBlock ψ a b ∧
    Q.sepForm ψ (Q.Jm a) (Q.Jp b) = 0 ∧
    Q.sepForm ψ (Q.V a) (Q.V b) = hankelForm Q.isBlock ψ a b ∧
    Q.sepForm ψ (Q.Jm a) (Q.J0 b) = (Q.ε : ℂ) * hankelForm Q.isBlock ψ a b ∧
    Q.sepForm ψ (Q.Jp a) (Q.J0 b) = 0 ∧
    Q.sepForm ψ (Q.J0 a) (Q.J0 b) = 0 := by
  have hs1 : (Q.s 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.s_pos' (g := 1) (by norm_num)).ne'
  have hs0 : (Q.s 0 : ℂ) = 1 := by rw [Q.s_zero']; simp
  have hε : (Q.ε : ℂ) = (Q.s 1 : ℂ) ^ 2 / (Q.s 2 : ℂ) := by
    rw [← Q.s_one_sq_div_s_two]; push_cast; ring
  have hDP : Q.P ≤ Q.Dg := Nat.le_mul_of_pos_left _ Q.isBlock.1
  -- the pairings on the cyclic bases
  have hmm : ∀ a b, Q.sepForm ψ (Q.Jm a) (Q.Jm b) = 1 * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ 1 fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, hs0, Q.omegaSym_lo ψ (by omega),
        Q.chiS_of_lt_P 0 ψ (by omega)]
      simp
  have hpp : ∀ a b, Q.sepForm ψ (Q.Jp a) (Q.Jp b) = 1 * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ 1 fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, Q.omegaSym_hi ψ (by omega),
        show (1 + 1) * Q.Dg + (i + j) - 2 * Q.Dg = i + j by omega, Q.chiS_of_lt_P 1 ψ (by omega)]
      field_simp
  have hmp : ∀ a b, Q.sepForm ψ (Q.Jm a) (Q.Jp b) = 0 * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ 0 fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, Q.omegaSym_mid ψ (by omega) (by omega)]
      ring
  have hm0 : ∀ a b, Q.sepForm ψ (Q.Jm a) (Q.J0 b) = (Q.ε : ℂ) * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ _ fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, Q.omegaSym_hi ψ (by omega),
        show (0 + 2) * Q.Dg + (i + j) - 2 * Q.Dg = i + j by omega, Q.chiS_of_lt_P 1 ψ (by omega),
        hs0, hε]
      ring
  have hp0 : ∀ a b, Q.sepForm ψ (Q.Jp a) (Q.J0 b) = 0 * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ 0 fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, Q.omegaSym_eq_zero ψ (by omega)]
      ring
  have h00 : ∀ a b, Q.sepForm ψ (Q.J0 a) (Q.J0 b) = 0 * hankelForm Q.isBlock ψ a b :=
    Q.sep_copy_of_pow ψ 0 fun i hi j hj => by
      rw [Q.sep_copy_pow ψ (by norm_num) (by norm_num) hi hj, Q.omegaSym_eq_zero ψ (by omega)]
      ring
  refine ⟨by rw [hmm, one_mul], by rw [hpp, one_mul], by rw [hmp, zero_mul], ?_, hm0 a b,
    by rw [hp0, zero_mul], by rw [h00, zero_mul]⟩
  -- `V = (J_− + J_+)/√2`
  have hpm : Q.sepForm ψ (Q.Jp a) (Q.Jm b) = 0 := by rw [Q.sepForm_symm, hmp, zero_mul]
  have hc : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  simp only [V, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hmm, hpp, hmp, hpm]
  linear_combination (2 * hankelForm Q.isBlock ψ a b) * hc

/-! ### Proposition 5.5 -/

/-- `w̄ = max{κ, (1+λ)/u, u^{−2}}`. -/
def sepΛ : ℝ := max Q.isBlock.kappa (max ((1 + Q.lam) / Q.u) (1 / Q.u ^ 2))

/-- `χ̄ = λ^{d−1} Ψ` (with `Ψ` any bound for `max_m |ψ_m|`). -/
def sepχ (Ψ : ℝ) : ℝ := Q.lam ^ (Q.d - 1) * Ψ

lemma norm_cg_le {g : ℕ} (hg : g < 3) : ‖Q.cg g‖ ≤ Q.lam := Q.mg.cg_le g hg

lemma norm_cg_pm {g : ℕ} (hg : g < 2) : ‖Q.cg g‖ = Q.lam := by
  have := Q.two_le_lam
  have hg' : g = 0 ∨ g = 1 := by omega
  rcases hg' with rfl | rfl
  · simp [cg, abs_of_pos (show 0 < Q.lam by linarith)]
  · simp [cg, abs_of_pos (show 0 < Q.lam by linarith)]

lemma oneΛ_le {g : ℕ} (hg : g < 3) : (Q.N g).oneΛ (Q.cg g) Q.u (Q.u ^ 2) ≤ Q.sepΛ := by
  unfold Grid.oneΛ sepΛ
  have hu := Q.u_pos
  refine max_le_max le_rfl (max_le_max ?_ le_rfl)
  exact div_le_div_of_nonneg_right (by linarith [Q.norm_cg_le hg]) hu.le

lemma sepΛ_nonneg : 0 ≤ Q.sepΛ := Q.isBlock.kappa_nonneg.trans (le_max_left _ _)

lemma inv_u_sq_le_sepΛ : 1 / Q.u ^ 2 ≤ Q.sepΛ := (le_max_right _ _).trans (le_max_right _ _)

lemma sepχ_nonneg {Ψ : ℝ} (hΨ0 : 0 ≤ Ψ) : 0 ≤ Q.sepχ Ψ := by
  have := Q.two_le_lam; unfold sepχ; positivity

/-- The entry bound of Lemma 5.2(iii) for `𝒩_∓` is `w̄χ̄/(u²ρ^{P−d+1})`. -/
lemma oneM_eq {g : ℕ} (hg : g < 2) (Ψ : ℝ) :
    (Q.N g).oneM (Q.cg g) Q.u (Q.u ^ 2) Ψ =
      Q.sepΛ * Q.sepχ Ψ / (Q.u ^ 2 * Q.ρ ^ (Q.P - Q.d + 1)) := by
  have hl : max 1 Q.lam = Q.lam := max_eq_right (by linarith [Q.two_le_lam])
  unfold Grid.oneM Grid.oneΛ sepΛ sepχ
  rw [Q.norm_cg_pm hg, hl]

/-- `|χ^g_m| ≤ χ̄` for `g < 3`. -/
lemma norm_chiS_le {g : ℕ} (hg : g < 3) (ψ : ℕ → ℂ) {Ψ : ℝ} (hΨ : ∀ m < Q.d, ‖ψ m‖ ≤ Ψ) (k : ℕ) :
    ‖Q.chiS g ψ k‖ ≤ Q.sepχ Ψ := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 Q.isBlock.1)
  have hl := Q.two_le_lam
  rw [chiS_apply, norm_mul, norm_pow]
  by_cases h : k / Q.P + k % Q.P < Q.d
  · rw [truncSymbol_of_lt _ h]
    refine mul_le_mul ?_ (hΨ _ h) (norm_nonneg _) (by positivity)
    calc ‖Q.cg g‖ ^ (k / Q.P) ≤ Q.lam ^ (k / Q.P) :=
          pow_le_pow_left₀ (norm_nonneg _) (Q.norm_cg_le hg) _
      _ ≤ Q.lam ^ (Q.d - 1) := pow_le_pow_right₀ (by linarith) (by omega)
  · rw [truncSymbol_of_le _ (by omega), norm_zero, mul_zero]; exact Q.sepχ_nonneg hΨ0

/-- Lemma 2.4(c) across two of the grids `𝒩_g`, `𝒩_{g'}` (which share the space `F`). -/
lemma cross_norm_apply_le (β : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ) {g g' : ℕ} {χb : ℝ} (hχ0 : 0 ≤ χb)
    (hχ : ∀ r i r' i', ‖β ((Q.N g).chain r i) ((Q.N g').chain r' i')‖ ≤ χb) {x y : Q.F}
    {col col' : ℕ} {L L' : ℝ} (hx : (Q.N g).HasExp x col L) (hy : (Q.N g').HasExp y col' L') :
    ‖β x y‖ ≤ L * L' * χb := by
  have hL0 := hx.l1_nonneg
  obtain ⟨s, pos, w, rfl, -, hl⟩ := hx
  obtain ⟨s', pos', w', rfl, -, hl'⟩ := hy
  unfold Grid.chainSum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h0' : 0 ≤ ∑ o ∈ s', ‖w' o‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖∑ b ∈ s', w' b * ∑ a ∈ s, w a * β ((Q.N g).chain (pos a).1 (pos a).2)
          ((Q.N g').chain (pos' b).1 (pos' b).2)‖
      ≤ ∑ b ∈ s', ‖w' b‖ * ∑ a ∈ s, ‖w a‖ * χb := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun a _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hχ _ _ _ _) (norm_nonneg _)
    _ = (∑ a ∈ s, ‖w a‖) * (∑ b ∈ s', ‖w' b‖) * χb := by
        have e : ∑ a ∈ s, ‖w a‖ * χb = (∑ a ∈ s, ‖w a‖) * χb := (Finset.sum_mul _ _ _).symm
        simp_rw [e]
        rw [← Finset.sum_mul]
        ring
    _ ≤ L * L' * χb := mul_le_mul_of_nonneg_right (mul_le_mul hl hl' h0' hL0) hχ0

/-- Every coordinate of `𝒩_g` has an expansion with `‖ŵ^g_p‖₁ ≤ w̄` (for `g = 0` a recursion
coordinate is `u^{-1} ĥ^0_{j,i}`). -/
lemma hasExp_N (hP : 2 * Q.d ≤ Q.P) {g : ℕ} (hg : g < 3) (p : Fin Q.d × Fin Q.P) :
    ∃ col, (Q.N g).HasExp ((Q.N g).phi p.1 p.2) col Q.sepΛ := by
  have hOG := Q.N_isOneGroup hP g
  by_cases hn : (p.2 : ℕ) < (Q.N g).n p.1
  · exact ⟨_, (Grid.oneGroup_hasExp_nongap hOG p.1.2 hn).mono le_rfl (Q.oneΛ_le hg)⟩
  · push Not at hn
    refine ⟨_, ((Q.N g).hasExp_gap p.1.2 hn p.2.2).mono le_rfl ?_⟩
    refine le_trans ?_ Q.inv_u_sq_le_sepΛ
    have hu := Q.u_pos
    have hρ : 1 ≤ Q.ρ ^ (p.2 : ℕ) := one_le_pow₀ Q.one_lt_ρ.le
    show (Q.u ^ 2 * Q.ρ ^ (p.2 : ℕ))⁻¹ ≤ 1 / Q.u ^ 2
    rw [one_div]
    exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hρ)

/-- The Schur test with the count `dP` for a form on `F` whose chain entries (in the chain bases of
`𝒩_g`, `𝒩_{g'}`) are bounded by `χ̄`: `‖m‖ ≤ dP w̄²χ̄`. -/
lemma formNorm_cross_le (hP : 2 * Q.d ≤ Q.P) (m : Q.F →ₗ[ℂ] Q.F →ₗ[ℂ] ℂ) {g g' : ℕ} (hg : g < 3)
    (hg' : g' < 3) {χb : ℝ} (hχ0 : 0 ≤ χb)
    (hχ : ∀ r i r' i', ‖m ((Q.N g).chain r i) ((Q.N g').chain r' i')‖ ≤ χb) :
    formNorm m ≤ (Q.Dg : ℝ) * (Q.sepΛ ^ 2 * χb) := by
  set φ := EuclideanSpace.basisFun (Fin Q.d × Fin Q.P) ℂ
  have hφ : ∀ (h : ℕ) (p : Fin Q.d × Fin Q.P), φ p = (Q.N h).phi p.1 p.2 :=
    fun h p => by rw [(Q.N h).phi_fin p]; simp [φ]
  have hcard : Fintype.card (Fin Q.d × Fin Q.P) = Q.Dg := by simp
  refine formNorm_le_card_mul φ m (N := Q.Dg) (by have := Q.sepΛ_nonneg; positivity)
    (fun p q => ?_) (fun p => ?_) (fun q => ?_)
  · obtain ⟨c1, h1⟩ := Q.hasExp_N hP hg p
    obtain ⟨c2, h2⟩ := Q.hasExp_N hP hg' q
    rw [hφ g p, hφ g' q, show Q.sepΛ ^ 2 * χb = Q.sepΛ * Q.sepΛ * χb by ring]
    exact Q.cross_norm_apply_le m hχ0 hχ h1 h2
  · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])
  · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])

/-- Chain entries of `M_1` are bounded by `χ̄`. -/
lemma m1_chain_le (ψ : ℕ → ℂ) {Ψ : ℝ} (hΨ : ∀ m < Q.d, ‖ψ m‖ ≤ Ψ) (r i r' i' : ℕ) :
    ‖Q.m1 ψ ((Q.N 0).chain r i) ((Q.N 1).chain r' i')‖ ≤ Q.sepχ Ψ := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 Q.isBlock.1)
  by_cases h : r < Q.d ∧ i < Q.P
  · by_cases h' : r' < Q.d ∧ i' < Q.P
    · have e1 : (Q.N 0).chain r i = (Q.N 0).chainBasis (⟨r, h.1⟩, ⟨i, h.2⟩) :=
        ((Q.N 0).chainBasis_apply (⟨r, h.1⟩, ⟨i, h.2⟩)).symm
      have e2 : (Q.N 1).chain r' i' = (Q.N 1).chainBasis (⟨r', h'.1⟩, ⟨i', h'.2⟩) :=
        ((Q.N 1).chainBasis_apply (⟨r', h'.1⟩, ⟨i', h'.2⟩)).symm
      rw [e1, e2, m1, Matrix.toLinearMap₂_apply_basis, Matrix.of_apply]
      split_ifs
      · exact Q.norm_chiS_le (by norm_num) ψ hΨ _
      · rw [norm_zero]; exact Q.sepχ_nonneg hΨ0
    · rw [(Q.N 1).chain_of_not h', map_zero, norm_zero]; exact Q.sepχ_nonneg hΨ0
  · rw [(Q.N 0).chain_of_not h, map_zero, LinearMap.zero_apply, norm_zero]
    exact Q.sepχ_nonneg hΨ0

/-- Chain entries of `M_2` are bounded by `χ̄`. -/
lemma m2_chain_le (ψ : ℕ → ℂ) {Ψ : ℝ} (hΨ : ∀ m < Q.d, ‖ψ m‖ ≤ Ψ) (r i r' i' : ℕ) :
    ‖Q.m2 ψ ((Q.N 0).chain r i) ((Q.N 2).chain r' i')‖ ≤ Q.sepχ Ψ := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 Q.isBlock.1)
  by_cases h : r < Q.d ∧ i < Q.P
  · by_cases h' : r' < Q.d ∧ i' < Q.P
    · have e1 : (Q.N 0).chain r i = (Q.N 0).chainBasis (⟨r, h.1⟩, ⟨i, h.2⟩) :=
        ((Q.N 0).chainBasis_apply (⟨r, h.1⟩, ⟨i, h.2⟩)).symm
      have e2 : (Q.N 2).chain r' i' = (Q.N 2).chainBasis (⟨r', h'.1⟩, ⟨i', h'.2⟩) :=
        ((Q.N 2).chainBasis_apply (⟨r', h'.1⟩, ⟨i', h'.2⟩)).symm
      rw [e1, e2, m2, Matrix.toLinearMap₂_apply_basis, Matrix.of_apply]
      split_ifs
      · exact Q.norm_chiS_le (by norm_num) ψ hΨ _
      · rw [norm_zero]; exact Q.sepχ_nonneg hΨ0
    · rw [(Q.N 2).chain_of_not h', map_zero, norm_zero]; exact Q.sepχ_nonneg hΨ0
  · rw [(Q.N 0).chain_of_not h, map_zero, LinearMap.zero_apply, norm_zero]
    exact Q.sepχ_nonneg hΨ0

/-- Cauchy–Schwarz for two terms. -/
lemma cs2 {a0 a1 b0 b1 X Y : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : a0 ^ 2 + a1 ^ 2 ≤ X ^ 2) (hb : b0 ^ 2 + b1 ^ 2 ≤ Y ^ 2) :
    a0 * b0 + a1 * b1 ≤ X * Y := by
  have h1 : (a0 * b0 + a1 * b1) ^ 2 ≤ (X * Y) ^ 2 := by
    have : (a0 * b0 + a1 * b1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
    calc _ ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := this
      _ ≤ X ^ 2 * Y ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
      _ = (X * Y) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1

/-- The decomposition `β(x,y) = β^−(x_−,y_−) + β^+(x_+,y_+) + s_+(M_1(x_−,y_+) + M_1(y_−,x_+))
+ ε(M_2(x_−,y_0) + M_2(y_−,x_0))`, with `x_g = π_g x`. -/
theorem sepForm_decomp (ψ : ℕ → ℂ) (x y : Q.E) :
    Q.sepForm ψ x y =
      Q.betaN 0 ψ (Q.piG 0 x) (Q.piG 0 y) + Q.betaN 1 ψ (Q.piG 1 x) (Q.piG 1 y) +
      ((Q.s 1 : ℝ) : ℂ) * (Q.m1 ψ (Q.piG 0 x) (Q.piG 1 y) + Q.m1 ψ (Q.piG 0 y) (Q.piG 1 x)) +
      (Q.ε : ℂ) * (Q.m2 ψ (Q.piG 0 x) (Q.piG 2 y) + Q.m2 ψ (Q.piG 0 y) (Q.piG 2 x)) := by
  obtain ⟨h00, h11, h01, h02, h12, h22⟩ := Q.blockStructure ψ
  have e : ∀ g g' (u v : Q.F), Q.sepForm ψ (Q.iota g u) (Q.iota g' v) = Q.pullForm' ψ g g' u v :=
    fun _ _ _ _ => rfl
  conv_lhs => rw [← Q.sum_iota_piG x, ← Q.sum_iota_piG y]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, LinearMap.add_apply]
  rw [Q.sepForm_symm ψ (Q.iota 1 _) (Q.iota 0 _), Q.sepForm_symm ψ (Q.iota 2 _) (Q.iota 0 _),
    Q.sepForm_symm ψ (Q.iota 2 _) (Q.iota 1 _)]
  simp only [e, h00, h11, h01, h02, h12, h22, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply]
  ring

/-- The real inequality behind `formNorm_sepForm_le_blocks` (three applications of `cs2`). -/
lemma blocks_real {A M1 M2 s e n0 n1 n2 k0 k1 k2 X Y : ℝ} (hA : 0 ≤ A) (hM1 : 0 ≤ M1)
    (hM2 : 0 ≤ M2) (hs : 0 ≤ s) (he : 0 ≤ e) (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2)
    (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hX : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = X ^ 2) (hY : k0 ^ 2 + k1 ^ 2 + k2 ^ 2 = Y ^ 2) :
    A * (n0 * k0 + n1 * k1) + s * (M1 * (n0 * k1 + n1 * k0)) + e * (M2 * (n0 * k2 + n2 * k0)) ≤
      (A + s * M1 + e * M2) * X * Y := by
  have c1 : n0 * k0 + n1 * k1 ≤ X * Y := cs2 hn0 hn1 hk0 hk1 hX0 hY0 (by nlinarith) (by nlinarith)
  have c2 : n0 * k1 + n1 * k0 ≤ X * Y := cs2 hn0 hn1 hk1 hk0 hX0 hY0 (by nlinarith) (by nlinarith)
  have c3 : n0 * k2 + n2 * k0 ≤ X * Y := cs2 hn0 hn2 hk2 hk0 hX0 hY0 (by nlinarith) (by nlinarith)
  calc _ ≤ A * (X * Y) + s * (M1 * (X * Y)) + e * (M2 * (X * Y)) := by gcongr
    _ = _ := by ring

/-- `‖β‖ ≤ max(‖β^−‖, ‖β^+‖) + s_+‖M_1‖ + ε‖M_2‖` (the off-diagonal part splits into two pieces
`((0, A), (A^⊤, 0))` of norm `‖A‖`). -/
theorem formNorm_sepForm_le_blocks (ψ : ℕ → ℂ) :
    formNorm (Q.sepForm ψ) ≤ max (formNorm (Q.betaN 0 ψ)) (formNorm (Q.betaN 1 ψ)) +
      Q.s 1 * formNorm (Q.m1 ψ) + Q.ε * formNorm (Q.m2 ψ) := by
  have hA0 : 0 ≤ max (formNorm (Q.betaN 0 ψ)) (formNorm (Q.betaN 1 ψ)) :=
    (formNorm_nonneg _).trans (le_max_left _ _)
  have hs1 := Q.s_pos' (g := 1) (by norm_num)
  have hε := Q.ε_pos
  have h1 := formNorm_nonneg (Q.m1 ψ)
  have h2 := formNorm_nonneg (Q.m2 ψ)
  refine formNorm_le_of_bound _
    (add_nonneg (add_nonneg hA0 (mul_nonneg hs1.le h1)) (mul_nonneg hε.le h2)) fun x y => ?_
  have hx := Q.sum_norm_sq_piG x
  have hy := Q.sum_norm_sq_piG y
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hx hy
  have hs1n : ‖((Q.s 1 : ℝ) : ℂ)‖ = Q.s 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hs1.le]
  have hεn : ‖(Q.ε : ℂ)‖ = Q.ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  rw [Q.sepForm_decomp ψ x y]
  refine le_trans ?_ (blocks_real hA0 h1 h2 hs1.le hε.le (norm_nonneg (Q.piG 0 x))
    (norm_nonneg (Q.piG 1 x)) (norm_nonneg (Q.piG 2 x)) (norm_nonneg (Q.piG 0 y))
    (norm_nonneg (Q.piG 1 y)) (norm_nonneg (Q.piG 2 y)) (norm_nonneg x) (norm_nonneg y) hx hy)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add ((norm_apply_le_formNorm _ _ _).trans ?_)
      ((norm_apply_le_formNorm _ _ _).trans ?_)
    · rw [mul_assoc]; gcongr; exact le_max_left _ _
    · rw [mul_assoc]; gcongr; exact le_max_right _ _
  · rw [norm_mul, hs1n]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hs1.le
    rw [mul_add]
    refine add_le_add ((norm_apply_le_formNorm _ _ _).trans_eq (by ring))
      ((norm_apply_le_formNorm _ _ _).trans_eq (by ring))
  · rw [norm_mul, hεn]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hε.le
    rw [mul_add]
    refine add_le_add ((norm_apply_le_formNorm _ _ _).trans_eq (by ring))
      ((norm_apply_le_formNorm _ _ _).trans_eq (by ring))

/-- **Proposition 5.5** (for `P ≥ 2d`; crude count `dP` in place of `2d²` in the middle term,
inherited from Lemma 5.2(iii), DEVIATIONS, Forms F4): with `χ̄ = λ^{d−1}Ψ` (`|ψ_m| ≤ Ψ`) and
`w̄ = max{κ, (1+λ)/u, u^{−2}}`,
`‖β‖ ≤ ‖β_K‖ + dP · w̄χ̄/(u²ρ^{P−d+1}) + ε(u³+1) dP w̄²χ̄`. -/
theorem sepForm_formNorm_le (hP : 2 * Q.d ≤ Q.P) (ψ : ℕ → ℂ) {Ψ : ℝ}
    (hΨ : ∀ m < Q.d, ‖ψ m‖ ≤ Ψ) :
    formNorm (Q.sepForm ψ) ≤ formNorm (hankelForm Q.isBlock ψ) +
      (Q.Dg : ℝ) * (Q.sepΛ * Q.sepχ Ψ / (Q.u ^ 2 * Q.ρ ^ (Q.P - Q.d + 1))) +
      Q.ε * (Q.u ^ 3 + 1) * ((Q.Dg : ℝ) * (Q.sepΛ ^ 2 * Q.sepχ Ψ)) := by
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (hΨ 0 Q.isBlock.1)
  have hχ0 := Q.sepχ_nonneg hΨ0
  have hB : ∀ g < 2, formNorm (Q.betaN g ψ) ≤ formNorm (hankelForm Q.isBlock ψ) +
      (Q.Dg : ℝ) * (Q.sepΛ * Q.sepχ Ψ / (Q.u ^ 2 * Q.ρ ^ (Q.P - Q.d + 1))) := by
    intro g hg
    have := Grid.oneGroup_formNorm_le (Q.N_isOneGroup hP g) ψ hΨ
    rw [Q.oneM_eq hg] at this
    exact this
  have hm1 : formNorm (Q.m1 ψ) ≤ (Q.Dg : ℝ) * (Q.sepΛ ^ 2 * Q.sepχ Ψ) :=
    Q.formNorm_cross_le hP _ (by norm_num) (by norm_num) hχ0 (Q.m1_chain_le ψ hΨ)
  have hm2 : formNorm (Q.m2 ψ) ≤ (Q.Dg : ℝ) * (Q.sepΛ ^ 2 * Q.sepχ Ψ) :=
    Q.formNorm_cross_le hP _ (by norm_num) (by norm_num) hχ0 (Q.m2_chain_le ψ hΨ)
  have hs1 : Q.s 1 = Q.ε * Q.u ^ 3 := Q.s_one
  have hε := Q.ε_pos
  have hu := Q.u_pos
  refine (Q.formNorm_sepForm_le_blocks ψ).trans ?_
  rw [hs1]
  have hmax := max_le (hB 0 (by norm_num)) (hB 1 (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left hm1 (show 0 ≤ Q.ε * Q.u ^ 3 by positivity),
    mul_le_mul_of_nonneg_left hm2 hε.le]

end SepParams

end Gadget

end InvSubset
