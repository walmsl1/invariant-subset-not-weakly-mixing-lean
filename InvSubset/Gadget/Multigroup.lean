/-
InvSubset/Gadget/Multigroup.lean — `G`-group grids (paper Definition 4.3) and Lemma 4.4 (a), (b), (d),
with the facts (F1)–(F3) of its proof. Part (c) is in `Gadget/Table.lean`.

Paper labels: `lem:lowpowers` (Lemma 4.2), `def:multigroup` (Definition 4.3),
 `lem:multigroup` (Lemma 4.4), `subsec:grids` (Section 4.1),
 "A separation lemma for several groups" (Section 4.2), `eq:lowdiff` (4.8), `eq:lowinter` (4.10),
 `eq:lowcomp` (4.11), `eq:mg-scales` (4.12), `eq:gadget` (4.13), `eq:mg-u` (4.14).

Paper (`inverse_hyp.tex`), Section 4.2 "A separation lemma for several groups":

  "Definition 4.3. Let (K,t,e) be a block of dimension d ≥ 1, let G ≥ 1 be an integer, λ ≥ 2,
   u ∈ (0,1), ρ > 1, and let P ≥ d+2 be an integer. A G-group grid with parameters (λ,u) is a grid
   of Section 4.1 with r_* = Gd rows of length c = P and ℓ = 1, arranged in groups σ = 1,…,G of d
   consecutive rows with first rows r_σ = (σ−1)d, such that for each σ and 0 ≤ j < d the row
   r_σ + j has gap scale γ_σ; for j = 0 a copy head with isometry J_σ and copy scale s_σ; and for
   j ≥ 1 a recursion head of length d−j with polynomial c_σ z and head scale Γ_σ; where
     Γ_σ = u s_σ, γ_σ = u² s_σ, |c_σ| ≤ λ (c_σ = 0 allowed), s_1 = 1, s_{σ+1} ≤ u γ_σ (σ < G). (4.12)
   Thus, for 0 ≤ j < d and 0 ≤ i < P,
     h_{r_σ,i} = s_σ J_σ t^i e (i < d),
     h_{r_σ+j,i} = c_σ h_{r_σ+j−1,i+1} + Γ_σ φ_{r_σ+j,i} (j ≥ 1, i+j < d),
     h_{r_σ+j,i} = γ_σ ρ^i φ_{r_σ+j,i} (i+j ≥ d).                                   (4.13)
   We write (E,S,J_1e) for its block (J_1e = h_{0,0}, dim E = GdP), D for its comparison operator,
   and Z_c = Σ_{σ=1}^G c_σ J_σ t J_σ^*."

  "Lemma 4.4. Let 0 < τ,η ≤ 1, ρ = (1+τ)^{1/d}, B = max{1+τ, max_{0≤k<d} ‖t^k‖}, and
     C_1 = max{(1+τ)κ, (1+τ)(1+λ)}, M_0 = (1+λ)^d (κ'+1),
     C_2 = 2κ(3+κ') + 2d²[(1+τ)(1+λ) + κ'].
   Consider a G-group grid with parameters (λ,u), and suppose that
     (2Gd−1) C_1 u ≤ η/(2(d+1)B²),   (G/2) C_2 u ≤ 1,   M_0 ≤ u⁶ ρ^{P−1}.          (4.14)
   Then:
   (a) J_1K,…,J_GK reduce D, and DJ_σ = J_σ t for each σ.
   (b) Σ_∂ ≤ (2Gd−1)C_1u. Hence ‖S−D‖ ≤ η, and the estimates (4.8)–(4.10) hold for every polynomial of
       degree at most d and each copy head J_σK.
   (c) There is an operator Y with ‖Y‖ ≤ 1 and ‖S^P − Z_c − Y‖ ≤ (G/2) C_2 u ≤ 1; hence
       ‖S^P − Z_c‖ ≤ 2.
   (d) The chain vectors of each group lie in the span of the coordinates of that group, and
       S^{dP} J_σ = (s_{σ+1}/s_σ) J_{σ+1} for σ < G."

  Proof, Step 1: "(F1) By induction along the rows of a group, (4.13) shows that the chain vectors
   of group σ lie in the span of its coordinates; conversely the coordinates of group σ are
   combinations of chain vectors of group σ. (F2) By (4.12), s_{σ+1}/γ_σ ≤ u, s_{σ+1}/Γ_σ ≤ u², and
   s_{σ+1}/s_σ ≤ u³. (F3) Iterating (4.13), for 0 ≤ j < d, h_{r_σ+j,0} = c_σ^j h_{r_σ,j} + Γ_σ Σ_{k<j}
   c_σ^k φ_{r_σ+j−k,k} […]. Hence ‖h_{r_σ+j,0}‖ ≤ s_σ(λ^j κ' + u Σ_{k<j} λ^k) ≤ s_σ M_0."

Letters: the paper's group index `σ` is `g` in Lean and in the comments below.

Lean (see DEVIATIONS, Gadget F1–F5):
* Groups are numbered `g = 0, …, G−1` (paper: `1, …, G`); group `g` has rows `g·d + j`, `j < d`.
* A `G`-group grid is the record `MGData`; `MGData.grid` is the corresponding `Grid`, so
  (E, S, D, chain vectors, the boundary sum `bd`) are those of `Grid/Basic.lean` and `Grid/RowShift.lean`.
  `J_g = grid.J (g·d) (U g)`.
* (F3) is proved in the form `‖h_{r_g+j,i}‖ ≤ s_g (1+λ)^j (κ'+1)` for `i + j < d`, which implies the
  paper's bound `≤ s_g M_0` and is what the proof uses.
* Lemma 4.4 takes any `B` with `1+τ ≤ B` and `‖t^k‖ ≤ B` (`k < d`), and any `ρ > 1` with
  `ρ^d ≤ 1+τ` (the paper's `ρ = (1+τ)^{1/d}` qualifies).
* (a): the reduction is stated as `D J_g = J_g t` and `D* J_g = J_g t*` (DEVIATIONS, Gadget F3).
* Lemma 4.4 (b) is `MGData.lowPowers`, and Lemma 4.4 (c) is `MGData.longPower` in `InvSubset/Gadget/Table.lean`.
-/
import InvSubset.Grid.LowPowers
import InvSubset.Blocks.Hankel

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- **A `G`-group grid** (paper Definition 4.3), with groups numbered `0, …, G−1`. The field `NG` is
the paper's `G`, `lam` its `λ`, `cg g` the coefficient `c_g`, `s g` the copy scale `s_g`, and `U g`
the isometry with `J_g = place_{g d} ∘ U g`. -/
structure MGData (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] where
  t : K →L[ℂ] K
  e : K
  d : ℕ
  isBlock : IsBlock t e d
  NG : ℕ
  P : ℕ
  ρ : ℝ
  u : ℝ
  lam : ℝ
  U : ℕ → (K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
  cg : ℕ → ℂ
  s : ℕ → ℝ
  one_le_NG : 1 ≤ NG
  P_ge : d + 2 ≤ P
  one_lt_ρ : 1 < ρ
  u_pos : 0 < u
  u_lt_one : u < 1
  two_le_lam : 2 ≤ lam
  cg_le : ∀ g < NG, ‖cg g‖ ≤ lam
  s_zero : s 0 = 1
  s_pos : ∀ g < NG, 0 < s g
  /-- `s_{g+1} ≤ u γ_g = u · u² s_g` -/
  s_succ : ∀ g, g + 1 < NG → s (g + 1) ≤ u * (u ^ 2 * s g)

namespace MGData

variable (M : MGData K)

lemma d_pos : 1 ≤ M.d := M.isBlock.1

/-- The head of row `r = g d + j`: a copy head for `j = 0`, else a recursion head of length `d − j`
with polynomial `c_g z` and head scale `Γ_g = u s_g`. -/
def head (r : ℕ) : Grid.Head K M.d :=
  if r % M.d = 0 then .copy (M.U (r / M.d)) (M.s (r / M.d))
  else .recur (M.d - r % M.d) (C (M.cg (r / M.d)) * X) (M.u * M.s (r / M.d))

lemma div_lt_NG {r : ℕ} (hr : r < M.NG * M.d) : r / M.d < M.NG :=
  (Nat.div_lt_iff_lt_mul M.d_pos).2 hr

/-- The `Grid` of a `G`-group grid: `r_* = G d`, `c = P`, `ℓ = 1`, `γ_r = u² s_{g(r)}`. -/
def grid : Grid K where
  t := M.t
  e := M.e
  d := M.d
  isBlock := M.isBlock
  rs := M.NG * M.d
  ℓ := 1
  c := M.P
  ρ := M.ρ
  γ := fun r => M.u ^ 2 * M.s (r / M.d)
  head := M.head
  one_le_rs := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := M.one_le_NG; omega)
    (by have := M.d_pos; omega))
  one_le_ℓ := le_rfl
  c_ge := M.P_ge
  one_lt_ρ := M.one_lt_ρ
  γ_pos := fun r hr => mul_pos (pow_pos M.u_pos 2) (M.s_pos _ (M.div_lt_NG hr))
  head_zero := ⟨M.U 0, M.s 0, by simp [head]⟩
  copy_pos := fun r hr U s h => by
    unfold head at h
    split_ifs at h
    cases h
    exact M.s_pos _ (M.div_lt_NG hr)
  recur_ok := fun r hr n a Γ h => by
    unfold head at h
    split_ifs at h with h0
    cases h
    have hd := M.d_pos
    have hmod : r % M.d < M.d := Nat.mod_lt _ (by omega)
    refine ⟨?_, by omega, by omega, ?_, mul_pos M.u_pos (M.s_pos _ (M.div_lt_NG hr))⟩
    · rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at h0
      · exact h
    · exact (natDegree_C_mul_le _ _).trans (by simp)

@[simp] lemma grid_t : M.grid.t = M.t := rfl
@[simp] lemma grid_e : M.grid.e = M.e := rfl
@[simp] lemma grid_d : M.grid.d = M.d := rfl
@[simp] lemma grid_rs : M.grid.rs = M.NG * M.d := rfl
@[simp] lemma grid_ℓ : M.grid.ℓ = 1 := rfl
@[simp] lemma grid_c : M.grid.c = M.P := rfl
@[simp] lemma grid_ρ : M.grid.ρ = M.ρ := rfl
@[simp] lemma grid_γ (r : ℕ) : M.grid.γ r = M.u ^ 2 * M.s (r / M.d) := rfl
@[simp] lemma grid_head (r : ℕ) : M.grid.head r = M.head r := rfl

/-! ### Rows `g d + j` -/

lemma row_div {g j : ℕ} (hj : j < M.d) : (g * M.d + j) / M.d = g := by
  have hd := M.d_pos
  rw [show g * M.d + j = j + M.d * g by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hj, zero_add]

lemma row_mod {g j : ℕ} (hj : j < M.d) : (g * M.d + j) % M.d = j := by
  rw [show g * M.d + j = j + M.d * g by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

lemma row_lt {g j : ℕ} (hg : g < M.NG) (hj : j < M.d) : g * M.d + j < M.grid.rs := by
  rw [grid_rs]
  calc g * M.d + j < g * M.d + M.d := by omega
    _ = (g + 1) * M.d := by ring
    _ ≤ M.NG * M.d := Nat.mul_le_mul_right _ hg

/-- `J_g = place_{g d} ∘ U_g`. -/
def Jg (g : ℕ) : K →L[ℂ] M.grid.E := M.grid.J (g * M.d) (M.U g)

lemma head_copy (g : ℕ) : M.grid.head (g * M.d) = .copy (M.U g) (M.s g) := by
  have := M.row_div (g := g) (j := 0) M.d_pos
  have h2 := M.row_mod (g := g) (j := 0) M.d_pos
  simp only [add_zero] at this h2
  simp [head, this, h2]

lemma head_recur {g j : ℕ} (hj0 : 1 ≤ j) (hj : j < M.d) :
    M.grid.head (g * M.d + j) = .recur (M.d - j) (C (M.cg g) * X) (M.u * M.s g) := by
  simp [head, M.row_div hj, M.row_mod hj, show j ≠ 0 by omega]

lemma n_row {g j : ℕ} (hj : j < M.d) : M.grid.n (g * M.d + j) = M.d - j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [add_zero, M.grid.n_copy (M.head_copy g)]; simp
  · rw [M.grid.n_recur (M.head_recur hj0 hj)]

lemma Jg_apply (g : ℕ) (v : K) : M.Jg g v = M.grid.J (g * M.d) (M.U g) v := rfl

lemma norm_Jg {g : ℕ} (hg : g < M.NG) (v : K) : ‖M.Jg g v‖ = ‖v‖ :=
  M.grid.norm_J (by simpa using M.row_lt hg M.d_pos) _ v

lemma adjoint_Jg_Jg {g : ℕ} (hg : g < M.NG) (v : K) :
    ContinuousLinearMap.adjoint (M.Jg g) (M.Jg g v) = v :=
  M.grid.adjoint_J_J (by simpa using M.row_lt hg M.d_pos) _ v

lemma adjoint_Jg_Jg_of_ne {g g' : ℕ} (h : g ≠ g') (v : K) :
    ContinuousLinearMap.adjoint (M.Jg g') (M.Jg g v) = 0 := by
  refine M.grid.adjoint_J_J_of_ne ?_ _ _ v
  intro h'
  exact h (Nat.eq_of_mul_eq_mul_right M.d_pos h')

lemma inner_Jg_Jg_of_ne {g g' : ℕ} (h : g ≠ g') (v w : K) : ⟪M.Jg g v, M.Jg g' w⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, M.adjoint_Jg_Jg_of_ne (Ne.symm h), inner_zero_right]

lemma opNorm_Jg_le {g : ℕ} (hg : g < M.NG) : ‖M.Jg g‖ ≤ 1 :=
  M.grid.opNorm_J_le (by simpa using M.row_lt hg M.d_pos) _

/-! ### The chain vectors (4.13) -/

/-- (4.13), copy heads: `h_{r_g,i} = s_g J_g t^i e` (`i < d`). -/
lemma chain_copy {g i : ℕ} (hg : g < M.NG) (hi : i < M.d) :
    M.grid.chain (g * M.d) i = (M.s g : ℂ) • M.Jg g ((M.t ^ i) M.e) := by
  have := M.grid.chain_copy (by simpa using M.row_lt hg M.d_pos) (M.head_copy g) hi
  simpa [Jg] using this

/-- (4.13), recursion heads: `h_{r_g+j,i} = c_g h_{r_g+j−1,i+1} + Γ_g φ_{r_g+j,i}` (`j ≥ 1`, `i+j < d`). -/
lemma chain_recur {g j i : ℕ} (hg : g < M.NG) (hj0 : 1 ≤ j) (hij : i + j < M.d) :
    M.grid.chain (g * M.d + j) i = M.cg g • M.grid.chain (g * M.d + j - 1) (i + 1) +
      ((M.u * M.s g : ℝ) : ℂ) • M.grid.phi (g * M.d + j) i := by
  have h := M.grid.chain_recur (M.row_lt hg (by omega)) (M.head_recur hj0 (by omega))
    (show i < M.d - j by omega)
  rw [h]
  congr 1
  simp [Finset.sum_range_succ, coeff_C_mul]

/-- (4.13), gaps: `h_{r_g+j,i} = γ_g ρ^i φ_{r_g+j,i}` (`i+j ≥ d`, `i < P`). -/
lemma chain_gap {g j i : ℕ} (hg : g < M.NG) (hj : j < M.d) (hij : M.d ≤ i + j) (hi : i < M.P) :
    M.grid.chain (g * M.d + j) i =
      ((M.u ^ 2 * M.s g * M.ρ ^ i : ℝ) : ℂ) • M.grid.phi (g * M.d + j) i := by
  rw [M.grid.chain_gap (M.row_lt hg hj) (by rw [M.n_row hj]; omega) hi, gvec]
  simp [M.row_div hj]

/-- The chain vectors past the last group vanish: `h_{G d, i} = 0`. -/
lemma chain_last (i : ℕ) : M.grid.chain (M.NG * M.d) i = 0 :=
  M.grid.chain_of_rs_le i (by simp)

/-! ### (F3) -/

/-- (F3), in the form used: `‖h_{r_g+j,i}‖ ≤ s_g (1+λ)^j (κ'+1)` for `i + j < d`. -/
lemma norm_chain_head_le {g : ℕ} (hg : g < M.NG) :
    ∀ j i, i + j < M.d →
      ‖M.grid.chain (g * M.d + j) i‖ ≤ M.s g * ((1 + M.lam) ^ j * (M.isBlock.kappa' + 1)) := by
  have hs := M.s_pos g hg
  have hκ' : 0 ≤ M.isBlock.kappa' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlam : 0 ≤ M.lam := by linarith [M.two_le_lam]
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [add_zero, M.chain_copy hg (by omega), norm_smul, M.norm_Jg hg]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((M.isBlock.norm_pow_apply_le_kappa' ⟨i, by omega⟩).trans (by linarith)) hs.le
  | succ j ih =>
    intro i hi
    rw [M.chain_recur hg (by omega) hi, show g * M.d + (j + 1) - 1 = g * M.d + j by omega]
    have h1 := ih (i + 1) (by omega)
    have hphi := M.grid.norm_phi_le (g * M.d + (j + 1)) i
    have hpow : 1 ≤ (1 + M.lam) ^ j * (M.isBlock.kappa' + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
    calc ‖M.cg g • M.grid.chain (g * M.d + j) (i + 1) +
          ((M.u * M.s g : ℝ) : ℂ) • M.grid.phi (g * M.d + (j + 1)) i‖
        ≤ M.lam * (M.s g * ((1 + M.lam) ^ j * (M.isBlock.kappa' + 1))) + M.u * M.s g * 1 := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul (M.cg_le g hg) h1 (norm_nonneg _) hlam
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (mul_pos M.u_pos hs)]
            exact mul_le_mul_of_nonneg_left hphi (mul_pos M.u_pos hs).le
      _ ≤ M.lam * (M.s g * ((1 + M.lam) ^ j * (M.isBlock.kappa' + 1))) +
            M.s g * ((1 + M.lam) ^ j * (M.isBlock.kappa' + 1)) := by
          have : M.u * M.s g * 1 ≤ M.s g * 1 := by
            nlinarith [M.u_lt_one]
          nlinarith
      _ = M.s g * ((1 + M.lam) ^ (j + 1) * (M.isBlock.kappa' + 1)) := by ring

/-- `M_0 = (1+λ)^d (κ'+1)`. -/
def M0 : ℝ := (1 + M.lam) ^ M.d * (M.isBlock.kappa' + 1)

lemma kappa'_nonneg : 0 ≤ M.isBlock.kappa' := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma kappa'_le_M0 : M.isBlock.kappa' ≤ M.M0 := by
  have hlam : 0 ≤ M.lam := by linarith [M.two_le_lam]
  have := M.kappa'_nonneg
  have : 1 ≤ (1 + M.lam) ^ M.d := one_le_pow₀ (by linarith)
  unfold M0; nlinarith

/-- (F3): `‖h_{r_g+j,0}‖ ≤ s_g M_0` for `j < d`. -/
lemma norm_chain_zero_le {g j : ℕ} (hg : g < M.NG) (hj : j < M.d) :
    ‖M.grid.chain (g * M.d + j) 0‖ ≤ M.s g * M.M0 := by
  refine (M.norm_chain_head_le hg j 0 (by omega)).trans ?_
  have hlam : 0 ≤ M.lam := by linarith [M.two_le_lam]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) hj.le) (by linarith [M.kappa'_nonneg])) (M.s_pos g hg).le

/-! ### (F2) -/

/-- (F2): `s_{g+1} / s_g ≤ u³`. -/
lemma s_succ_le {g : ℕ} (hg : g + 1 < M.NG) : M.s (g + 1) ≤ M.u ^ 3 * M.s g := by
  have := M.s_succ g hg; nlinarith

/-! ### Orthogonality of the copies -/

/-- `‖Σ_g J_g a_g‖² = Σ_g ‖a_g‖²` (the ranges `J_g K` are mutually orthogonal). -/
lemma norm_sq_sum_Jg (a : ℕ → K) :
    ‖∑ g ∈ Finset.range M.NG, M.Jg g (a g)‖ ^ 2 = ∑ g ∈ Finset.range M.NG, ‖a g‖ ^ 2 := by
  have h : ⟪∑ g ∈ Finset.range M.NG, M.Jg g (a g), ∑ g ∈ Finset.range M.NG, M.Jg g (a g)⟫_ℂ =
      ∑ g ∈ Finset.range M.NG, ⟪a g, a g⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [inner_sum, Finset.sum_eq_single g]
    · exact M.grid.inner_J (by simpa using M.row_lt (Finset.mem_range.1 hg) M.d_pos) _ _ _
    · intro g' _ hg'; exact M.inner_Jg_Jg_of_ne (Ne.symm hg') _ _
    · intro h; exact absurd hg h
  have h2 := congrArg RCLike.re h
  rw [inner_self_eq_norm_sq, map_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [inner_self_eq_norm_sq]

/-- Bessel: `Σ_g ‖J_g^* x‖² ≤ ‖x‖²`. -/
lemma sum_norm_sq_adjoint_Jg_le (x : M.grid.E) :
    ∑ g ∈ Finset.range M.NG, ‖ContinuousLinearMap.adjoint (M.Jg g) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  set y := ∑ g ∈ Finset.range M.NG, M.Jg g (ContinuousLinearMap.adjoint (M.Jg g) x)
  have hy := M.norm_sq_sum_Jg (fun g => ContinuousLinearMap.adjoint (M.Jg g) x)
  have hxy : RCLike.re ⟪x, y⟫_ℂ = ‖y‖ ^ 2 := by
    rw [hy, inner_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
  have hle : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    rw [← hxy]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hyx : ‖y‖ ≤ ‖x‖ := by
    rcases (norm_nonneg y).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  rw [← hy]
  exact pow_le_pow_left₀ (norm_nonneg _) hyx 2

/-- **Orthogonal sum over the copies.** If `‖A_g‖ ≤ b` for all `g < G`, then
`‖Σ_g J_g A_g J_g^*‖ ≤ b`. -/
lemma norm_sum_Jg_le (A : ℕ → K →L[ℂ] K) {b : ℝ} (hb : 0 ≤ b) (hA : ∀ g < M.NG, ‖A g‖ ≤ b) :
    ‖∑ g ∈ Finset.range M.NG, M.Jg g ∘L A g ∘L ContinuousLinearMap.adjoint (M.Jg g)‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  have h1 := M.norm_sq_sum_Jg (fun g => A g (ContinuousLinearMap.adjoint (M.Jg g) x))
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
  have h2 : ∑ g ∈ Finset.range M.NG, ‖A g (ContinuousLinearMap.adjoint (M.Jg g) x)‖ ^ 2 ≤
      b ^ 2 * ‖x‖ ^ 2 := by
    calc _ ≤ ∑ g ∈ Finset.range M.NG, b ^ 2 * ‖ContinuousLinearMap.adjoint (M.Jg g) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ((A g).le_opNorm _ |>.trans ?_) 2
          exact mul_le_mul_of_nonneg_right (hA g (Finset.mem_range.1 hg)) (norm_nonneg _)
      _ = b ^ 2 * ∑ g ∈ Finset.range M.NG, ‖ContinuousLinearMap.adjoint (M.Jg g) x‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ b ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (M.sum_norm_sq_adjoint_Jg_le x) (sq_nonneg _)
  rw [← h1] at h2
  have : ‖∑ g ∈ Finset.range M.NG, M.Jg g (A g (ContinuousLinearMap.adjoint (M.Jg g) x))‖ ^ 2 ≤
      (b * ‖x‖) ^ 2 := by rw [mul_pow]; exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp this

/-! ### Lemma 4.4 (a) -/

/-- **Lemma 4.4 (a)**: `D J_g = J_g t`. -/
theorem D_comp_Jg {g : ℕ} (hg : g < M.NG) : M.grid.D ∘L M.Jg g = M.Jg g ∘L M.t := by
  ext1 v
  exact M.grid.D_J (by simpa using M.row_lt hg M.d_pos) (M.head_copy g) v

/-- **Lemma 4.4 (a)**: `D* J_g = J_g t*`, i.e. `J_g K` reduces `D`. -/
theorem adjoint_D_comp_Jg {g : ℕ} (hg : g < M.NG) :
    ContinuousLinearMap.adjoint M.grid.D ∘L M.Jg g = M.Jg g ∘L ContinuousLinearMap.adjoint M.t := by
  have h := M.grid.adjJ_aeval_D (by simpa using M.row_lt hg M.d_pos) (M.head_copy g) X
  simp only [aeval_X] at h
  have h2 := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint] at h2
  exact h2

/-! ### Lemma 4.4 (b): the boundary sum -/

/-- `C_1 = max{(1+τ)κ, (1+τ)(1+λ)}`. -/
def C1 (τ : ℝ) : ℝ := max ((1 + τ) * M.isBlock.kappa) ((1 + τ) * (1 + M.lam))

lemma one_le_C1 {τ : ℝ} (hτ : 0 ≤ τ) : 1 ≤ M.C1 τ := by
  have := M.two_le_lam
  exact le_trans (by nlinarith) (le_max_right _ _)

lemma norm_xiLast_le : ‖M.grid.xiLast‖ ≤ M.isBlock.kappa := by
  have hb : (blockBasis M.grid.isBlock : Basis (Fin M.d) ℂ K) = M.isBlock.powBasis :=
    Basis.eq_of_apply_eq fun i => by
      rw [IsBlock.powBasis_apply]; exact blockBasis_apply M.grid.isBlock i
  unfold xiLast xi IsBlock.kappa
  erw [hb]
  exact Finset.single_le_sum (f := fun i : Fin M.d =>
      ‖LinearMap.toContinuousLinearMap (M.isBlock.powBasis.coord i)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

lemma row_decomp {r : ℕ} (hr : r < M.grid.rs) :
    ∃ g j, g < M.NG ∧ j < M.d ∧ r = g * M.d + j :=
  ⟨r / M.d, r % M.d, M.div_lt_NG (by simpa using hr), Nat.mod_lt _ (by have := M.d_pos; omega),
    by rw [mul_comm]; exact (Nat.div_add_mod r M.d).symm⟩

lemma rho_pos : 0 < M.ρ := by linarith [M.one_lt_ρ]

lemma rho_pow_le {τ : ℝ} (hρd : M.ρ ^ M.d ≤ 1 + τ) {k : ℕ} (hk : k ≤ M.d) : M.ρ ^ k ≤ 1 + τ :=
  (pow_le_pow_right₀ M.one_lt_ρ.le hk).trans hρd

lemma norm_gvec_le {r : ℕ} (hr : r < M.grid.rs) (i : ℕ) :
    ‖M.grid.gvec r i‖ ≤ M.u ^ 2 * M.s (r / M.d) * M.ρ ^ i := by
  have h : 0 ≤ M.u ^ 2 * M.s (r / M.d) * M.ρ ^ i :=
    (mul_pos (mul_pos (pow_pos M.u_pos 2) (M.s_pos _ (M.div_lt_NG (by simpa using hr))))
      (pow_pos M.rho_pos i)).le
  unfold gvec
  rw [norm_smul, grid_γ, grid_ρ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  exact (mul_le_mul_of_nonneg_left (M.grid.norm_phi_le r i) h).trans (by rw [mul_one])

/-- The head part of the boundary sum of row `r` is at most `C_1 u`. -/
lemma bdRow_head_le {τ : ℝ} (hτ : 0 ≤ τ) (hρd : M.ρ ^ M.d ≤ 1 + τ) {r : ℕ} (hr : r < M.grid.rs) :
    M.grid.bdRow r ≤ M.C1 τ * M.u + (if r + 1 < M.grid.rs then
      ‖M.grid.chain (r + 1) 0‖ / (M.grid.γ r * M.grid.ρ ^ (M.grid.c - 1)) else 0) := by
  unfold bdRow
  refine add_le_add ?_ le_rfl
  obtain ⟨g, j, hg, hj, rfl⟩ := M.row_decomp hr
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hu1 := M.u_lt_one
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [add_zero, M.head_copy g]
    simp only [grid_γ, grid_ρ, grid_d]
    rw [show g * M.d / M.d = g by simpa using M.row_div (g := g) (j := 0) M.d_pos]
    have hx := M.norm_xiLast_le
    have hk : 0 ≤ M.isBlock.kappa := M.isBlock.kappa_nonneg
    calc ‖M.grid.xiLast‖ * (M.u ^ 2 * M.s g) * M.ρ ^ M.d / M.s g
        = ‖M.grid.xiLast‖ * M.ρ ^ M.d * M.u ^ 2 := by field_simp
      _ ≤ M.isBlock.kappa * (1 + τ) * M.u := by
          have h1 : ‖M.grid.xiLast‖ * M.ρ ^ M.d ≤ M.isBlock.kappa * (1 + τ) :=
            mul_le_mul hx hρd (pow_pos M.rho_pos _).le hk
          have h2 : M.u ^ 2 ≤ M.u := by nlinarith
          calc ‖M.grid.xiLast‖ * M.ρ ^ M.d * M.u ^ 2 ≤ M.isBlock.kappa * (1 + τ) * M.u ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ M.C1 τ * M.u := by
          refine mul_le_mul_of_nonneg_right ?_ hu.le
          rw [mul_comm]; exact le_max_left _ _
  · rw [M.head_recur hj0 hj]
    simp only
    -- `recDefect = g_{r,d−j} − c_g h_{r−1,d−j+1}`, both gap vectors in columns `≤ d`
    have hdef : M.grid.recDefect (g * M.d + j) (M.d - j) (C (M.cg g) * X) =
        M.grid.gvec (g * M.d + j) (M.d - j) -
          M.cg g • M.grid.chain (g * M.d + j - 1) (M.d - j + 1) := by
      simp [recDefect, Finset.sum_range_succ, coeff_C_mul]
    rw [hdef]
    have hrow : g * M.d + j - 1 = g * M.d + (j - 1) := by omega
    have hPd := M.P_ge
    have hgap := M.chain_gap hg (show j - 1 < M.d by omega) (show M.d ≤ M.d - j + 1 + (j - 1) by omega)
      (show M.d - j + 1 < M.P by omega)
    rw [hrow, hgap]
    have hn1 : ‖M.grid.gvec (g * M.d + j) (M.d - j)‖ ≤ M.u ^ 2 * M.s g * (1 + τ) := by
      refine (M.norm_gvec_le (M.row_lt hg hj) _).trans ?_
      rw [M.row_div hj]
      exact mul_le_mul_of_nonneg_left (M.rho_pow_le hρd (by omega)) (by positivity)
    have hn2 : ‖M.cg g • (((M.u ^ 2 * M.s g * M.ρ ^ (M.d - j + 1) : ℝ) : ℂ) •
        M.grid.phi (g * M.d + (j - 1)) (M.d - j + 1))‖ ≤ M.lam * (M.u ^ 2 * M.s g * (1 + τ)) := by
      have hpos : 0 ≤ M.u ^ 2 * M.s g * M.ρ ^ (M.d - j + 1) :=
        (mul_pos (mul_pos (pow_pos hu 2) hs) (pow_pos M.rho_pos _)).le
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      refine mul_le_mul (M.cg_le g hg) ?_ (mul_nonneg hpos (norm_nonneg _))
        (by linarith [M.two_le_lam])
      calc M.u ^ 2 * M.s g * M.ρ ^ (M.d - j + 1) * ‖M.grid.phi (g * M.d + (j - 1)) (M.d - j + 1)‖
          ≤ M.u ^ 2 * M.s g * M.ρ ^ (M.d - j + 1) * 1 :=
            mul_le_mul_of_nonneg_left (M.grid.norm_phi_le _ _) hpos
        _ ≤ M.u ^ 2 * M.s g * (1 + τ) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (M.rho_pow_le hρd (by omega)) (by positivity)
    have hΓ : 0 < M.u * M.s g := mul_pos hu hs
    rw [div_le_iff₀ hΓ]
    calc ‖M.grid.gvec (g * M.d + j) (M.d - j) - M.cg g • (((M.u ^ 2 * M.s g *
          M.ρ ^ (M.d - j + 1) : ℝ) : ℂ) • M.grid.phi (g * M.d + (j - 1)) (M.d - j + 1))‖
        ≤ M.u ^ 2 * M.s g * (1 + τ) + M.lam * (M.u ^ 2 * M.s g * (1 + τ)) :=
          (norm_sub_le _ _).trans (add_le_add hn1 hn2)
      _ = ((1 + τ) * (1 + M.lam)) * M.u * (M.u * M.s g) := by ring
      _ ≤ M.C1 τ * M.u * (M.u * M.s g) := by
          gcongr
          exact le_max_right _ _

/-- The row-end part of the boundary sum of row `r` (`r + 1 < r_*`) is at most `u ≤ C_1 u`. -/
lemma bdRow_end_le {τ : ℝ} (hτ : 0 ≤ τ) (hM0 : M.M0 ≤ M.u ^ 6 * M.ρ ^ (M.P - 1)) {r : ℕ}
    (hr : r + 1 < M.grid.rs) :
    ‖M.grid.chain (r + 1) 0‖ / (M.grid.γ r * M.grid.ρ ^ (M.grid.c - 1)) ≤ M.C1 τ * M.u := by
  obtain ⟨g, j, hg, hj, rfl⟩ := M.row_decomp (show r < M.grid.rs by omega)
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hu1 := M.u_lt_one
  have hρP : 0 < M.ρ ^ (M.P - 1) := pow_pos M.rho_pos _
  -- in both cases `‖h_{r+1,0}‖ ≤ s_g M_0`
  have hnorm : ‖M.grid.chain (g * M.d + j + 1) 0‖ ≤ M.s g * M.M0 := by
    by_cases hj1 : j + 1 < M.d
    · rw [add_assoc]; exact M.norm_chain_zero_le hg hj1
    · have hj1 : j + 1 = M.d := by omega
      have hg1 : g + 1 < M.NG := by
        by_contra hcon
        have : g + 1 = M.NG := by omega
        simp only [grid_rs] at hr
        rw [add_assoc, hj1, ← this] at hr
        nlinarith
      rw [add_assoc, hj1, show g * M.d + M.d = (g + 1) * M.d by ring,
        M.chain_copy (by omega) M.d_pos, norm_smul, M.norm_Jg (by omega), pow_zero,
        ContinuousLinearMap.one_apply, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (M.s_pos _ (by omega))]
      have he : ‖M.e‖ ≤ M.M0 := by
        have := M.isBlock.norm_pow_apply_le_kappa' ⟨0, M.d_pos⟩
        simp only [pow_zero, ContinuousLinearMap.one_apply] at this
        exact this.trans M.kappa'_le_M0
      have h3 := M.s_succ_le hg1
      have : M.u ^ 3 ≤ 1 := pow_le_one₀ hu.le hu1.le
      have hM0nn : 0 ≤ M.M0 := M.kappa'_nonneg.trans M.kappa'_le_M0
      calc M.s (g + 1) * ‖M.e‖ ≤ (M.u ^ 3 * M.s g) * M.M0 :=
            mul_le_mul h3 he (norm_nonneg _) (mul_pos (pow_pos hu 3) hs).le
        _ ≤ M.s g * M.M0 :=
            mul_le_mul_of_nonneg_right (by nlinarith) hM0nn
  simp only [grid_γ, grid_ρ, grid_c]
  rw [M.row_div hj, div_le_iff₀ (by positivity)]
  calc ‖M.grid.chain (g * M.d + j + 1) 0‖ ≤ M.s g * M.M0 := hnorm
    _ ≤ M.s g * (M.u ^ 6 * M.ρ ^ (M.P - 1)) := mul_le_mul_of_nonneg_left hM0 hs.le
    _ = M.u ^ 4 * (M.u ^ 2 * M.s g * M.ρ ^ (M.P - 1)) := by ring
    _ ≤ M.C1 τ * M.u * (M.u ^ 2 * M.s g * M.ρ ^ (M.P - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : M.u ^ 4 ≤ M.u := by
          have : M.u ^ 3 ≤ 1 := pow_le_one₀ hu.le hu1.le
          nlinarith
        nlinarith [M.one_le_C1 hτ]

/-- **Lemma 4.4 (b), first assertion**: `bd ≤ (2Gd − 1) C_1 u`. -/
theorem bd_le {τ : ℝ} (hτ : 0 ≤ τ) (hρd : M.ρ ^ M.d ≤ 1 + τ)
    (hM0 : M.M0 ≤ M.u ^ 6 * M.ρ ^ (M.P - 1)) :
    M.grid.bd ≤ (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * (M.C1 τ * M.u) := by
  have hrow : ∀ r < M.grid.rs, M.grid.bdRow r ≤
      M.C1 τ * M.u + (if r + 1 < M.grid.rs then M.C1 τ * M.u else 0) := by
    intro r hr
    refine (M.bdRow_head_le hτ hρd hr).trans (add_le_add le_rfl ?_)
    split_ifs with h
    · exact M.bdRow_end_le hτ hM0 h
    · exact le_rfl
  obtain ⟨m, hm⟩ : ∃ m, M.grid.rs = m + 1 := ⟨M.grid.rs - 1, by have := M.grid.one_le_rs; omega⟩
  unfold bd
  calc ∑ r ∈ Finset.range M.grid.rs, M.grid.bdRow r
      ≤ ∑ r ∈ Finset.range M.grid.rs,
          (M.C1 τ * M.u + (if r + 1 < M.grid.rs then M.C1 τ * M.u else 0)) :=
        Finset.sum_le_sum fun r hr => hrow r (Finset.mem_range.1 hr)
    _ = (2 * (m : ℝ) + 1) * (M.C1 τ * M.u) := by
        rw [hm, Finset.sum_range_succ, if_neg (by omega), add_zero]
        rw [Finset.sum_congr rfl (g := fun _ => 2 * (M.C1 τ * M.u)) (fun r hr => by
          rw [if_pos (by have := Finset.mem_range.1 hr; omega)]; ring)]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ = (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * (M.C1 τ * M.u) := by
        rw [show (M.NG * M.d : ℕ) = m + 1 from hm]; push_cast; ring

/-- The conclusions of Lemma 4.2 for a grid: `‖S − D‖ ≤ η` and (4.8)–(4.11) for every polynomial of
degree `≤ d` and every copy head (the conclusion of `Grid.lowPowers`, as a proposition). -/
def LowPowersConcl {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (G : Grid K) (τ η : ℝ) : Prop :=
  ‖G.S - G.D‖ ≤ η ∧
    ∀ p : ℂ[X], p.natDegree ≤ G.d →
      ‖aeval G.S p - aeval G.D p‖ ≤ η * l1 p ∧
      ‖aeval G.S p‖ ≤ max ‖aeval G.t p‖ ((1 + τ) * l1 p) + η * l1 p ∧
      (∀ r < G.rs, ∀ U s, G.head r = .copy U s →
        ‖aeval G.S p ∘L G.J r U - G.J r U ∘L aeval G.t p‖ ≤ η * l1 p ∧
        ‖(ContinuousLinearMap.adjoint (aeval G.S p)) ∘L G.J r U -
          G.J r U ∘L (ContinuousLinearMap.adjoint (aeval G.t p))‖ ≤ η * l1 p) ∧
      ‖aeval G.S p - G.copyPart (aeval G.t p)‖ ≤ (1 + τ + η) * l1 p

/-- **Lemma 4.4 (b)**: under the first and third conditions of (4.14), `bd ≤ (2Gd−1)C_1 u`, and
`‖S − D‖ ≤ η` and (4.8)–(4.11) hold (for every copy head; (4.11) with the sum over all copy heads).
The paper's (b) stops at (4.10); (4.11) is an extra (DEVIATIONS, Gadget F9). -/
theorem lowPowers {τ η B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη1 : η ≤ 1)
    (hρd : M.ρ ^ M.d ≤ 1 + τ) (hB1 : 1 + τ ≤ B) (hBt : ∀ k < M.d, ‖M.t ^ k‖ ≤ B)
    (hu : (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * M.C1 τ * M.u ≤ η / (2 * (M.d + 1) * B ^ 2))
    (hM0 : M.M0 ≤ M.u ^ 6 * M.ρ ^ (M.P - 1)) :
    M.grid.bd ≤ (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * M.C1 τ * M.u ∧ LowPowersConcl M.grid τ η := by
  have hbd : M.grid.bd ≤ (2 * ((M.NG * M.d : ℕ) : ℝ) - 1) * M.C1 τ * M.u := by
    rw [mul_assoc]; exact M.bd_le hτ0.le hρd hM0
  refine ⟨hbd, ?_⟩
  have hB : 0 < B := by linarith
  have hδη : 2 * (M.grid.d + 1) * B ^ 2 * (η / (2 * (M.d + 1) * B ^ 2)) ≤ η := by
    rw [grid_d, mul_div_cancel₀]; positivity
  exact M.grid.lowPowers hτ0 hτ1 hρd hB1 hBt (hbd.trans hu) hδη hη1

/-! ### Lemma 4.4 (d) and (F1) -/

/-- Two operators `K → F` that agree on `t^i e` (`i < d`) are equal. -/
lemma ext_block {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {A B : K →L[ℂ] F}
    (h : ∀ i < M.d, A ((M.t ^ i) M.e) = B ((M.t ^ i) M.e)) : A = B := by
  apply ContinuousLinearMap.coe_injective
  refine M.isBlock.powBasis.ext fun i => ?_
  simpa using h i i.2

/-- **Lemma 4.4 (d)**: `S^{dP} J_g = (s_{g+1}/s_g) J_{g+1}` for `g + 1 < G`. -/
theorem S_pow_dP_comp_Jg {g : ℕ} (hg : g + 1 < M.NG) :
    (M.grid.S ^ (M.d * M.P)) ∘L M.Jg g = ((M.s (g + 1) / M.s g : ℝ) : ℂ) • M.Jg (g + 1) := by
  refine M.ext_block fun i hi => ?_
  have hs : (M.s g : ℂ) ≠ 0 := by exact_mod_cast (M.s_pos g (by omega)).ne'
  have h1 : M.Jg g ((M.t ^ i) M.e) = (M.s g : ℂ)⁻¹ • M.grid.chain (g * M.d) i := by
    rw [M.chain_copy (by omega) hi, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [ContinuousLinearMap.comp_apply, h1, map_smul,
    show M.d * M.P = M.d * M.grid.c from rfl, M.grid.S_pow_mul_c_chain,
    show g * M.d + M.d = (g + 1) * M.d by ring, M.chain_copy hg hi, smul_smul,
    ContinuousLinearMap.smul_apply]
  congr 1
  push_cast
  field_simp

/-- In the last group, `S^{dP} J_{G−1} = 0` (the chain ends). -/
theorem S_pow_dP_comp_Jg_last : (M.grid.S ^ (M.d * M.P)) ∘L M.Jg (M.NG - 1) = 0 := by
  refine M.ext_block fun i hi => ?_
  have hG := M.one_le_NG
  have hs : (M.s (M.NG - 1) : ℂ) ≠ 0 := by exact_mod_cast (M.s_pos _ (by omega)).ne'
  have h1 : M.Jg (M.NG - 1) ((M.t ^ i) M.e) =
      (M.s (M.NG - 1) : ℂ)⁻¹ • M.grid.chain ((M.NG - 1) * M.d) i := by
    rw [M.chain_copy (by omega) hi, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [ContinuousLinearMap.comp_apply, h1, map_smul,
    show M.d * M.P = M.d * M.grid.c from rfl, M.grid.S_pow_mul_c_chain,
    show (M.NG - 1) * M.d + M.d = M.NG * M.d by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hG], M.chain_last]
  simp

/-- The span of the coordinates of group `g`. -/
def groupSpan (g : ℕ) : Submodule ℂ M.grid.E :=
  Submodule.span ℂ {x | ∃ j i, j < M.d ∧ x = M.grid.phi (g * M.d + j) i}

/-- The span of the chain vectors of group `g`. -/
def chainSpan (g : ℕ) : Submodule ℂ M.grid.E :=
  Submodule.span ℂ {x | ∃ j i, j < M.d ∧ x = M.grid.chain (g * M.d + j) i}

lemma phi_mem_groupSpan {g j : ℕ} (hj : j < M.d) (i : ℕ) :
    M.grid.phi (g * M.d + j) i ∈ M.groupSpan g :=
  Submodule.subset_span ⟨j, i, hj, rfl⟩

lemma chain_mem_chainSpan {g j : ℕ} (hj : j < M.d) (i : ℕ) :
    M.grid.chain (g * M.d + j) i ∈ M.chainSpan g :=
  Submodule.subset_span ⟨j, i, hj, rfl⟩

lemma Jg_mem_groupSpan {g : ℕ} (v : K) : M.Jg g v ∈ M.groupSpan g := by
  show M.grid.place (g * M.d) (M.U g v) ∈ _
  erw [place_apply]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (by simpa using M.phi_mem_groupSpan (g := g) M.d_pos k)

/-- **(F1)**, first half = **Lemma 4.4 (d)**, first assertion: the chain vectors of group `g` lie in
the span of the coordinates of group `g`. -/
theorem chain_mem_groupSpan {g : ℕ} (hg : g < M.NG) :
    ∀ j < M.d, ∀ i, M.grid.chain (g * M.d + j) i ∈ M.groupSpan g := by
  intro j
  induction j with
  | zero =>
    intro _ i
    by_cases hi : i < M.d
    · rw [add_zero, M.chain_copy hg hi]
      exact Submodule.smul_mem _ _ (M.Jg_mem_groupSpan _)
    · by_cases hiP : i < M.P
      · rw [M.chain_gap hg M.d_pos (by omega) hiP]
        exact Submodule.smul_mem _ _ (M.phi_mem_groupSpan M.d_pos i)
      · rw [M.grid.chain_of_c_le _ (by simpa using (show M.P ≤ i by omega))]
        exact Submodule.zero_mem _
  | succ j ih =>
    intro hj i
    by_cases hij : i + (j + 1) < M.d
    · rw [M.chain_recur hg (by omega) hij, show g * M.d + (j + 1) - 1 = g * M.d + j by omega]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (ih (by omega) _))
        (Submodule.smul_mem _ _ (M.phi_mem_groupSpan hj i))
    · by_cases hiP : i < M.P
      · rw [M.chain_gap hg hj (by omega) hiP]
        exact Submodule.smul_mem _ _ (M.phi_mem_groupSpan hj i)
      · rw [M.grid.chain_of_c_le _ (by simpa using (show M.P ≤ i by omega))]
        exact Submodule.zero_mem _

/-- **(F1)**, second half: the coordinates of group `g` are combinations of chain vectors of
group `g`. -/
theorem phi_mem_chainSpan {g j : ℕ} (hg : g < M.NG) (hj : j < M.d) (i : ℕ) :
    M.grid.phi (g * M.d + j) i ∈ M.chainSpan g := by
  have hr := M.row_lt hg hj
  by_cases hiP : i < M.P
  swap
  · rw [M.grid.phi_of_not (by simp only [grid_c]; omega)]; exact Submodule.zero_mem _
  by_cases hgap : M.d ≤ i + j
  · rw [M.grid.phi_gap_eq hr (by rw [M.n_row hj]; omega) hiP]
    exact Submodule.smul_mem _ _ (M.chain_mem_chainSpan hj i)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [add_zero]
    -- copy head: `φ = J_g v`, `v = Σ ξ_k(v) t^k e`, `J_g t^k e = s_g⁻¹ h_{r_g,k}`
    obtain ⟨v, hv⟩ := M.grid.phi_eq_J (r := g * M.d) (show i < M.grid.d by simp; omega) (M.U g)
    rw [← hv, ← sum_xi M.grid.isBlock v, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hs : (M.s g : ℂ) ≠ 0 := by exact_mod_cast (M.s_pos g hg).ne'
    have : M.grid.J (g * M.d) (M.U g) ((M.grid.t ^ (k : ℕ)) M.grid.e) =
        (M.s g : ℂ)⁻¹ • M.grid.chain (g * M.d + 0) k := by
      rw [add_zero, M.chain_copy hg (by simpa using k.2), smul_smul, inv_mul_cancel₀ hs, one_smul]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (M.chain_mem_chainSpan M.d_pos k)
  · -- recursion head: `Γ_g φ = h_{r,i} − c_g h_{r−1,i+1}`, and row `r − 1` is in group `g`
    have hΓ : ((M.u * M.s g : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos M.u_pos (M.s_pos g hg)).ne'
    have hrec := M.chain_recur hg hj0 (show i + j < M.d by omega)
    have : M.grid.phi (g * M.d + j) i = ((M.u * M.s g : ℝ) : ℂ)⁻¹ •
        (M.grid.chain (g * M.d + j) i - M.cg g • M.grid.chain (g * M.d + (j - 1)) (i + 1)) := by
      rw [show g * M.d + (j - 1) = g * M.d + j - 1 by omega, hrec, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ hΓ, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (M.chain_mem_chainSpan hj i)
      (Submodule.smul_mem _ _ (M.chain_mem_chainSpan (by omega) _)))

end MGData

end Gadget

end InvSubset
