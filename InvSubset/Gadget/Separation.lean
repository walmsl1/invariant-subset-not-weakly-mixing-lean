/-
InvSubset/Gadget/Separation.lean — the grid `𝒢_ε` (paper Definition 4.5) and Proposition 4.6 (a), (b),
(c), (f). Parts (d), (e) are in `Gadget/Split.lean` and `Gadget/Reach.lean`.

Paper labels: `def:tower` (Definition 3.3), `lem:multigroup` (Lemma 4.4),
 `def:gadget` (Definition 4.5), `prop:gadget` (Proposition 4.6),
 "The separation grid with a small third copy" (Section 4.3), `subsec:gadgetform` (Section 5.3),
 `subsec:construction` (Section 7.1), `eq:lowdiff` (4.8), `eq:lowinter` (4.10), `eq:lowcomp` (4.11),
 `eq:mg-scales` (4.12), `eq:u` (4.15).

Paper (`inverse_hyp.tex`), Section 4.3 "The separation grid with a small third copy":

  "Definition 4.5. Let (K,t,e) be a block of dimension d ≥ 1, and let λ ≥ 2, u ∈ (0,1), ρ > 1,
   P ≥ d+2, and 0 < ε ≤ 1. The grid 𝒢_ε is the 3-group grid with parameters (λ,u) in which the groups are
   labeled −,+,0 (in this order) and
     c_− = −λ, c_+ = +λ, c_0 = 0;   s_− = 1, s_+ = εu³, s_0 = εu⁶.
   Conditions (4.12) hold: s_+ = εu·γ_− ≤ uγ_− and s_0 = uγ_+. The first rows of the groups are
   r_− = 0, r_+ = d, and r_0 = 2d. We write (E,S,J_−e) for the block, D for the comparison operator, and
     Z = J_+tJ_+^* − J_−tJ_−^*,   V = (1/√2)(J_− + J_+);
   thus Z_c = λZ."

  "Proposition 4.6. Let (K,t,e) be a block of dimension d ≥ 1, let 0 < τ,η ≤ 1 and λ ≥ 2, and let
   ρ, B, C_1, M_0, C_2 be as in Lemma 4.4. Fix u ∈ (0,1) with
     (6d−1) C_1 u ≤ η/(2(d+1)B²)   and   2 C_2 u ≤ 1,                                  (4.15)
   and an integer P_0 ≥ d+2 with M_0 ≤ u⁶ ρ^{P_0−1}. For every integer P ≥ P_0 and every ε ∈ (0,1]
   the grid 𝒢_ε satisfies:
   (a) Comparison. J_−K, J_+K, and J_0K reduce D, and DJ_σ = J_σ t for each σ. In particular DV = Vt.
   (b) Low powers. ‖S−D‖ ≤ η, and (4.8)–(4.10) hold for every polynomial of degree at most d and each of
       the three copy heads.
   (c) A long power. ‖S^P − λZ‖ ≤ 2.
   […]
   (f) The third copy. With π(z) = s_+^{-1} z^{dP} one has π(S)J_− = J_+ and π(S)J_+ = ε^{-1}J_0.
   […] The numbers u and P_0, and the bounds in (b)–(d), depend neither on P nor on ε […]."

Letters: the paper's group index `σ` is `g` in Lean and in the comments below.

Lean (DEVIATIONS, Gadget F1–F3, F7): `SepParams` holds the data of Definition 4.5; `SepParams.mg` is the
3-group grid, with groups `0, 1, 2` = `−, +, 0`. `P_0` enters only through `M_0 ≤ u⁶ρ^{P−1}` for
`P ≥ P_0` (`M0_le_of_le`). `P ≥ 2d` is not needed here; step (S2) of the construction (Section 7.1) asks for
it, for the forms of Section 5.3. The bound `u ≤ 1/60` (`SepParams.u_le`) is an extra. The isometry `V`, the maps `W_± = √2 J_±^*` and the properties of them
that (H1), (H3) of Definition 3.3 need are provided for the construction.
-/
import InvSubset.Gadget.Table

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- **The data of Definition 4.5**: a block, `λ ≥ 2`, `u ∈ (0,1)`, `ρ > 1`, `P ≥ d+2`, `ε ∈ (0,1]`,
and the three isometries `U_−, U_+, U_0 : K → ℂ^d` (so `J_g = place_{r_g} ∘ U_g`). -/
structure SepParams (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] where
  t : K →L[ℂ] K
  e : K
  d : ℕ
  isBlock : IsBlock t e d
  lam : ℝ
  u : ℝ
  ρ : ℝ
  P : ℕ
  ε : ℝ
  Um : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)
  Up : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)
  U0 : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)
  two_le_lam : 2 ≤ lam
  u_pos : 0 < u
  u_lt_one : u < 1
  one_lt_ρ : 1 < ρ
  P_ge : d + 2 ≤ P
  ε_pos : 0 < ε
  ε_le_one : ε ≤ 1

namespace SepParams

variable (Q : SepParams K)

/-- The isometries, by group. -/
def U (g : ℕ) : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin Q.d) :=
  if g = 0 then Q.Um else if g = 1 then Q.Up else Q.U0

/-- The coefficients `c_− = −λ`, `c_+ = λ`, `c_0 = 0`. -/
def cg (g : ℕ) : ℂ := if g = 0 then -(Q.lam : ℂ) else if g = 1 then (Q.lam : ℂ) else 0

/-- The copy scales `s_− = 1`, `s_+ = εu³`, `s_0 = εu⁶`. -/
def s (g : ℕ) : ℝ := if g = 0 then 1 else if g = 1 then Q.ε * Q.u ^ 3 else Q.ε * Q.u ^ 6

lemma s_zero' : Q.s 0 = 1 := by simp [s]
lemma s_one : Q.s 1 = Q.ε * Q.u ^ 3 := by simp [s]
lemma s_two : Q.s 2 = Q.ε * Q.u ^ 6 := by simp [s]

/-- **Definition 4.5**: `𝒢_ε` as a 3-group grid with parameters `(λ, u)`. -/
def mg : MGData K where
  t := Q.t
  e := Q.e
  d := Q.d
  isBlock := Q.isBlock
  NG := 3
  P := Q.P
  ρ := Q.ρ
  u := Q.u
  lam := Q.lam
  U := Q.U
  cg := Q.cg
  s := Q.s
  one_le_NG := by norm_num
  P_ge := Q.P_ge
  one_lt_ρ := Q.one_lt_ρ
  u_pos := Q.u_pos
  u_lt_one := Q.u_lt_one
  two_le_lam := Q.two_le_lam
  cg_le := fun g _ => by
    have := Q.two_le_lam
    unfold cg
    split_ifs
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    · rw [norm_zero]; linarith
  s_zero := by simp [s]
  s_pos := fun g _ => by
    have := Q.u_pos; have := Q.ε_pos
    unfold s; split_ifs <;> positivity
  s_succ := fun g hg => by
    have hu := Q.u_pos; have hε := Q.ε_pos; have hε1 := Q.ε_le_one
    have hg' : g = 0 ∨ g = 1 := by omega
    rcases hg' with rfl | rfl
    · rw [show (0 + 1 : ℕ) = 1 from rfl, Q.s_one, Q.s_zero']
      have : Q.ε * Q.u ^ 3 ≤ 1 * Q.u ^ 3 := mul_le_mul_of_nonneg_right hε1 (by positivity)
      nlinarith
    · rw [show (1 + 1 : ℕ) = 2 from rfl, Q.s_two, Q.s_one]
      ring_nf; exact le_rfl

@[simp] lemma mg_d : Q.mg.d = Q.d := rfl
@[simp] lemma mg_t : Q.mg.t = Q.t := rfl
@[simp] lemma mg_e : Q.mg.e = Q.e := rfl
@[simp] lemma mg_NG : Q.mg.NG = 3 := rfl
@[simp] lemma mg_P : Q.mg.P = Q.P := rfl
@[simp] lemma mg_ρ : Q.mg.ρ = Q.ρ := rfl
@[simp] lemma mg_u : Q.mg.u = Q.u := rfl
@[simp] lemma mg_lam : Q.mg.lam = Q.lam := rfl

/-- The space `E` of `𝒢_ε` (`dim E = 3dP`). -/
abbrev E : Type := Q.mg.grid.E

/-- The operator `S` of `𝒢_ε`. -/
abbrev S : Q.E →L[ℂ] Q.E := Q.mg.grid.S

/-- The comparison operator `D` of `𝒢_ε`. -/
abbrev D : Q.E →L[ℂ] Q.E := Q.mg.grid.D

/-- `J_− = J_0` of the 3-group grid (rows `0 … d−1`). -/
abbrev Jm : K →L[ℂ] Q.E := Q.mg.Jg 0
/-- `J_+` (rows `d … 2d−1`). -/
abbrev Jp : K →L[ℂ] Q.E := Q.mg.Jg 1
/-- `J_0` (rows `2d … 3d−1`). -/
abbrev J0 : K →L[ℂ] Q.E := Q.mg.Jg 2


/-- `Z = J_+ t J_+^* − J_− t J_−^*`. -/
def Z : Q.E →L[ℂ] Q.E :=
  Q.Jp ∘L Q.t ∘L ContinuousLinearMap.adjoint Q.Jp - Q.Jm ∘L Q.t ∘L ContinuousLinearMap.adjoint Q.Jm

/-- `Z_c = λ Z`. -/
lemma Zc_eq : Q.mg.Zc = (Q.lam : ℂ) • Q.Z := by
  simp only [MGData.Zc, mg_NG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Z]
  simp only [show Q.mg.cg 0 = -(Q.lam : ℂ) from by simp [mg, cg],
    show Q.mg.cg 1 = (Q.lam : ℂ) from by simp [mg, cg],
    show Q.mg.cg 2 = 0 from by simp [mg, cg], zero_smul, add_zero, smul_sub, neg_smul]
  rw [mg_t]
  abel

/-! ### Proposition 4.6: the size of `u` -/

/-- An extra, not in the paper: (4.15) forces `u ≤ 1/60`. -/
theorem u_le {τ η B : ℝ} (hτ : 0 ≤ τ) (hη1 : η ≤ 1) (hB1 : 1 + τ ≤ B)
    (hu : (6 * (Q.d : ℝ) - 1) * Q.mg.C1 τ * Q.u ≤ η / (2 * (Q.d + 1) * B ^ 2)) :
    Q.u ≤ 1 / 60 := by
  have hd : (1 : ℝ) ≤ Q.d := by exact_mod_cast Q.isBlock.1
  have hu0 := Q.u_pos
  have hC1 : 3 ≤ Q.mg.C1 τ := by
    have := Q.two_le_lam
    refine le_trans ?_ (le_max_right _ _)
    simp only [mg_lam]; nlinarith
  have hB : 1 ≤ B := by linarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have h1 : η / (2 * (Q.d + 1) * B ^ 2) ≤ 1 / (2 * (Q.d + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 5 * 3 * Q.u ≤ (6 * (Q.d : ℝ) - 1) * Q.mg.C1 τ * Q.u := by
    have : (5 : ℝ) ≤ 6 * Q.d - 1 := by linarith
    have := mul_le_mul this hC1 (by norm_num) (by linarith)
    nlinarith
  have h3 : 15 * Q.u ≤ 1 / (2 * (Q.d + 1)) := by linarith [hu.trans h1]
  have h4 : 1 / (2 * ((Q.d : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-! ### Proposition 4.6 (a): comparison -/

/-- **Proposition 4.6 (a)**: `D J_g = J_g t` and `D* J_g = J_g t*` for `g = −, +, 0`. -/
theorem comparison {g : ℕ} (hg : g < 3) :
    Q.D ∘L Q.mg.Jg g = Q.mg.Jg g ∘L Q.t ∧
      ContinuousLinearMap.adjoint Q.D ∘L Q.mg.Jg g = Q.mg.Jg g ∘L ContinuousLinearMap.adjoint Q.t :=
  ⟨Q.mg.D_comp_Jg hg, Q.mg.adjoint_D_comp_Jg hg⟩

/-- `J_−K ⊥ J_+K`. -/
lemma inner_Jm_Jp (v w : K) : ⟪Q.Jm v, Q.Jp w⟫_ℂ = 0 := Q.mg.inner_Jg_Jg_of_ne (by norm_num) v w

/-- `V = (J_− + J_+)/√2`. -/
def V : K →L[ℂ] Q.E := ((Real.sqrt 2)⁻¹ : ℂ) • (Q.Jm + Q.Jp)

/-- `V` is an isometry (since `J_−K ⊥ J_+K`). -/
lemma norm_V (v : K) : ‖Q.V v‖ = ‖v‖ := by
  have h := Q.mg.norm_sq_sum_Jg (fun g => if g < 2 then v else 0)
  simp only [mg_NG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  have hV : Q.V v = ((Real.sqrt 2)⁻¹ : ℂ) • (Q.Jm v + Q.Jp v) := rfl
  rw [hV, norm_smul]
  have hsq : ‖Q.Jm v + Q.Jp v‖ = Real.sqrt 2 * ‖v‖ := by
    have : ‖Q.Jm v + Q.Jp v‖ ^ 2 = (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [h, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  rw [hsq, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- `V` as a linear isometry (the `V_n` of the construction, Section 7.1). -/
def Vli : K →ₗᵢ[ℂ] Q.E where
  toLinearMap := Q.V.toLinearMap
  norm_map' := Q.norm_V

@[simp] lemma Vli_apply (v : K) : Q.Vli v = Q.V v := rfl

/-- **Proposition 4.6 (a)**, "in particular": `D V = V t`, and `D* V = V t*`. -/
theorem D_comp_V : Q.D ∘L Q.V = Q.V ∘L Q.t ∧
    ContinuousLinearMap.adjoint Q.D ∘L Q.V = Q.V ∘L ContinuousLinearMap.adjoint Q.t := by
  have hm := Q.comparison (g := 0) (by norm_num)
  have hp := Q.comparison (g := 1) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [V, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hm.1, hp.1]
  · rw [V, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hm.2, hp.2]

/-- For (H1) at separation levels: `(V K)^⊥` is invariant under `D` (so `V K` reduces `D`). -/
theorem D_mem_orth_range_V {x : Q.E}
    (hx : x ∈ (LinearMap.range Q.Vli.toLinearMap)ᗮ) :
    Q.D x ∈ (LinearMap.range Q.Vli.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal'] at hx ⊢
  rintro _ ⟨v, rfl⟩
  have h := congrArg (fun A => A v) Q.D_comp_V.2
  simp only [ContinuousLinearMap.comp_apply] at h
  show ⟪Q.D x, Q.V v⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, h]
  exact hx _ ⟨_, rfl⟩

/-- `W_± = √2 J_±^*`. -/
def Wp : Q.E →L[ℂ] K := (Real.sqrt 2 : ℂ) • ContinuousLinearMap.adjoint Q.Jp
def Wm : Q.E →L[ℂ] K := (Real.sqrt 2 : ℂ) • ContinuousLinearMap.adjoint Q.Jm

/-- (H3) at separation levels: `W_± V = I`. -/
theorem W_V (v : K) : Q.Wp (Q.V v) = v ∧ Q.Wm (Q.V v) = v := by
  have hpp := Q.mg.adjoint_Jg_Jg (g := 1) (by norm_num) v
  have hmm := Q.mg.adjoint_Jg_Jg (g := 0) (by norm_num) v
  have hpm := Q.mg.adjoint_Jg_Jg_of_ne (g := 0) (g' := 1) (by norm_num) v
  have hmp := Q.mg.adjoint_Jg_Jg_of_ne (g := 1) (g' := 0) (by norm_num) v
  have hs : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
      Complex.ofReal_one]
  have hs' : ((Real.sqrt 2)⁻¹ : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by rw [mul_comm, hs]
  constructor
  · simp only [Wp, V, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, map_smul,
      map_add, hpp, hpm]
    simp only [smul_zero, zero_add, add_zero, smul_smul, hs, hs', one_smul]
  · simp only [Wm, V, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, map_smul,
      map_add, hmm, hmp]
    simp only [smul_zero, zero_add, add_zero, smul_smul, hs, hs', one_smul]

/-- (H3) at separation levels: `(‖W_+ v‖² + ‖W_− v‖²)/2 ≤ ‖v‖²`. -/
theorem W_bessel (x : Q.E) : (‖Q.Wp x‖ ^ 2 + ‖Q.Wm x‖ ^ 2) / 2 ≤ ‖x‖ ^ 2 := by
  have h := Q.mg.sum_norm_sq_adjoint_Jg_le x
  simp only [mg_NG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have hn : ∀ y : K, ‖(Real.sqrt 2 : ℂ) • y‖ ^ 2 = 2 * ‖y‖ ^ 2 := by
    intro y
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
      Real.sq_sqrt (by norm_num)]
  simp only [Wp, Wm, ContinuousLinearMap.smul_apply, hn]
  nlinarith [sq_nonneg ‖ContinuousLinearMap.adjoint (Q.mg.Jg 2) x‖]

/-! ### Proposition 4.6 (b): low powers -/

/-- `M_0 ≤ u⁶ ρ^{P_0−1}` and `P ≥ P_0` give `M_0 ≤ u⁶ ρ^{P−1}`. -/
lemma M0_le_of_le {P0 : ℕ} (hM0 : Q.mg.M0 ≤ Q.u ^ 6 * Q.ρ ^ (P0 - 1)) (hP : P0 ≤ Q.P) :
    Q.mg.M0 ≤ Q.u ^ 6 * Q.ρ ^ (Q.P - 1) :=
  hM0.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Q.one_lt_ρ.le (by omega))
    (pow_pos Q.u_pos 6).le)

/-- **Proposition 4.6 (b)**: under the first condition of (4.15) and `M_0 ≤ u⁶ρ^{P_0−1}`,
`P ≥ P_0`: `‖S − D‖ ≤ η`, and (4.8)–(4.11) hold for every polynomial of degree `≤ d`, (4.10) for each
of the three copy heads and (4.11) with the sum over the three copy heads. The paper's (b) stops at
(4.10); (4.11) is an extra (DEVIATIONS, Gadget F9). -/
theorem lowPowers {τ η B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη1 : η ≤ 1)
    (hρd : Q.ρ ^ Q.d ≤ 1 + τ) (hB1 : 1 + τ ≤ B) (hBt : ∀ k < Q.d, ‖Q.t ^ k‖ ≤ B)
    (hu : (6 * (Q.d : ℝ) - 1) * Q.mg.C1 τ * Q.u ≤ η / (2 * (Q.d + 1) * B ^ 2))
    {P0 : ℕ} (hM0 : Q.mg.M0 ≤ Q.u ^ 6 * Q.ρ ^ (P0 - 1)) (hP : P0 ≤ Q.P) :
    MGData.LowPowersConcl Q.mg.grid τ η := by
  have h6 : (2 * ((Q.mg.NG * Q.mg.d : ℕ) : ℝ) - 1) = 6 * (Q.d : ℝ) - 1 := by
    simp only [mg_NG, mg_d]; push_cast; ring
  refine (Q.mg.lowPowers hτ0 hτ1 hη1 hρd hB1 hBt ?_ (Q.M0_le_of_le hM0 hP)).2
  rw [h6]; exact hu

/-- (4.10) for the copy head `J_g` of `𝒢_ε` (`g = −, +, 0`), in the form used later. -/
theorem lowInter {τ η : ℝ} (h : MGData.LowPowersConcl Q.mg.grid τ η) {g : ℕ} (hg : g < 3)
    {p : ℂ[X]} (hp : p.natDegree ≤ Q.d) :
    ‖aeval Q.S p ∘L Q.mg.Jg g - Q.mg.Jg g ∘L aeval Q.t p‖ ≤ η * l1 p ∧
    ‖ContinuousLinearMap.adjoint (aeval Q.S p) ∘L Q.mg.Jg g -
        Q.mg.Jg g ∘L ContinuousLinearMap.adjoint (aeval Q.t p)‖ ≤ η * l1 p :=
  (h.2 p hp).2.2.1 (g * Q.d) (Q.mg.row_lt (by simpa using hg) Q.isBlock.1) (Q.U g) (Q.s g)
    (Q.mg.head_copy g)

/-! ### Proposition 4.6 (c): a long power -/

/-- **Proposition 4.6 (c)**: under the second condition of (4.15), `‖S^P − λZ‖ ≤ 2`. -/
theorem longPower {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hρd : Q.ρ ^ Q.d ≤ 1 + τ)
    (hC2 : 2 * Q.mg.C2 τ * Q.u ≤ 1) : ‖Q.S ^ Q.P - (Q.lam : ℂ) • Q.Z‖ ≤ 2 := by
  have hC2nn : 0 ≤ Q.mg.C2 τ := by
    unfold MGData.C2
    have hκ := Q.mg.isBlock.kappa_nonneg
    have hκ' := Q.mg.kappa'_nonneg
    have hl : 0 ≤ Q.mg.lam := by simp only [mg_lam]; linarith [Q.two_le_lam]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) (by linarith))
      (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith)) hκ'))
  have h : (Q.mg.NG / 2 : ℝ) * Q.mg.C2 τ * Q.u ≤ 1 := by
    simp only [mg_NG]
    have : (3 / 2 : ℝ) * Q.mg.C2 τ * Q.u ≤ 2 * Q.mg.C2 τ * Q.u := by
      have := Q.u_pos; nlinarith
    push_cast; linarith
  have := Q.mg.norm_SP_sub_Zc_le hτ hτ1 hρd h
  rwa [Q.Zc_eq] at this

/-! ### Proposition 4.6 (f): the third copy -/

/-- `π(z) = s_+^{-1} z^{dP}`. -/
def pi : ℂ[X] := C ((Q.s 1)⁻¹ : ℂ) * X ^ (Q.d * Q.P)

/-- **Proposition 4.6 (f)**: `π(S) J_− = J_+`. -/
theorem pi_Jm : aeval Q.S Q.pi ∘L Q.Jm = Q.Jp := by
  have h := Q.mg.S_pow_dP_comp_Jg (g := 0) (by norm_num)
  have hs0 : Q.mg.s 0 = 1 := Q.mg.s_zero
  have hs1 : Q.mg.s 1 = Q.s 1 := rfl
  have hpos : (Q.s 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.mg.s_pos 1 (by norm_num)).ne'
  simp only [pi, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one]
  rw [smul_one_mul, ContinuousLinearMap.smul_comp]
  erw [h]
  rw [hs0, hs1, div_one, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by exact_mod_cast hpos), Complex.ofReal_one, one_smul]

/-- **Proposition 4.6 (f)**: `π(S) J_+ = ε^{-1} J_0`. -/
theorem pi_Jp : aeval Q.S Q.pi ∘L Q.Jp = ((Q.ε)⁻¹ : ℂ) • Q.J0 := by
  have h := Q.mg.S_pow_dP_comp_Jg (g := 1) (by norm_num)
  have hs1 : Q.mg.s 1 = Q.s 1 := rfl
  have hs2 : Q.mg.s 2 = Q.s 2 := rfl
  simp only [pi, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one]
  rw [smul_one_mul, ContinuousLinearMap.smul_comp]
  erw [h]
  rw [smul_smul]
  congr 1
  rw [hs1, show (1 + 1 : ℕ) = 2 from rfl, hs2, Q.s_one, Q.s_two]
  have hε : (Q.ε : ℂ) ≠ 0 := by exact_mod_cast Q.ε_pos.ne'
  have hu : (Q.u : ℂ) ≠ 0 := by exact_mod_cast Q.u_pos.ne'
  push_cast
  field_simp

end SepParams

end Gadget

end InvSubset
