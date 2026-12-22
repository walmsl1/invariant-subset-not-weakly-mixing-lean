/-
InvSubset/Gadget/Table.lean — Lemma 4.4 (c), via Step 3 of its proof (Table 1).

Paper labels: `lem:multigroup` (Lemma 4.4), `tab:onerow` (Table 1), `eq:onerow` (4.5).

Paper (`inverse_hyp.tex`), Lemma 4.4:

  "(c) There is an operator Y with ‖Y‖ ≤ 1 and ‖S^P − Z_c − Y‖ ≤ (G/2) C_2 u ≤ 1; hence
   ‖S^P − Z_c‖ ≤ 2."

  Proof, Step 3: "We compute S^P on the coordinates by (4.5); Table 1 lists all cases, and every
   coordinate occurs in exactly one of its rows. […] Define Y by the third column. Its nonzero
   values are multiples, of modulus at most 1, of distinct coordinate vectors, so ‖Y‖ ≤ 1. The
   operator Z_c vanishes outside the copy heads. Hence X = S^P − Z_c − Y vanishes on all coordinates
   with i ≥ d; its restriction to each copy head has norm at most κ(3+κ')u; and each of the
   Gd(d−1) coordinates with i < d outside the copy heads is mapped to a vector of norm at most
   [(1+τ)(1+λ)+κ']u. So ‖X‖ ≤ Gκ(3+κ')u + Gd²[(1+τ)(1+λ)+κ']u = (G/2)C_2u ≤ 1, which proves (c)."

  Table 1 (rows (1)–(7)), for φ_{r,i}, r = r_σ + j:
   (1) copy heads (j = 0, i < d); ‖X J_σ‖ ≤ κ(3+κ')u.
   (2) gaps inside a group, j < d−1, i ≥ d−j: S^Pφ = φ_{r+1,i} = Yφ.
   (3) interior of a recursion head, 1 ≤ j < d−1, i < d−j−1: S^Pφ = φ_{r+1,i} = Yφ.
   (4) last coordinate of a recursion head, 1 ≤ j < d−1, i = d−j−1: ‖Xφ‖ ≤ (1+τ)(1+λ)u.
   (5) last recursion coordinate of a group, j = d−1 ≥ 1, i = 0: ‖Xφ‖ ≤ [(1+τ)λ+κ']u.
   (6) gap of the last row of group σ < G: S^Pφ = Yφ = (s_{σ+1}/s_σ)φ_{r+1,i} (i ≥ d);
       ‖Xφ‖ ≤ κ'u (i < d).
   (7) gap of the last row of group G: S^Pφ = Yφ = 0.

Letters: the paper's group index `σ` is `g` in Lean and in the comments below.

Lean (DEVIATIONS, Gadget F4): `Y = S^P ∘ P_A`, where `P_A` is the coordinate projection onto the rows
(2), (3), (6, i ≥ d) of Table 1 (`InA`); it agrees with the paper's `Y` on every coordinate. The copy
part is split off with `Q_c = Σ_g J_g J_g^*`; the bound on the rest sums over the `G d · d`
coordinates with `i < d` (the paper's count `Gd(d−1)` is then bounded by `Gd²`, as in the paper).
-/
import InvSubset.Gadget.Multigroup

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

namespace MGData

variable (M : MGData K)

/-! ### Generalities -/

/-- `‖T‖ ≤ Σ_a ‖T φ_a‖` for an operator on a grid space. -/
lemma opNorm_le_sum_phi {G : Grid K} (T : G.E →L[ℂ] G.E) :
    ‖T‖ ≤ ∑ a : Fin G.rs × Fin G.c, ‖T (G.phi a.1 a.2)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  conv_lhs => rw [← G.sum_phi x]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := G.inner_phi_left a.1.2 a.2.2 x
  rw [← h]
  exact (norm_inner_le_norm _ _).trans (by
    have := G.norm_phi_le a.1 a.2; nlinarith [norm_nonneg x])

/-- Pythagoras for an orthonormal finite family. -/
lemma norm_sq_sum_orth {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (c : ι → ℂ) (ψ : ι → E)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪ψ a, ψ b⟫_ℂ = 0) (hn : ∀ a ∈ s, ⟪ψ a, ψ a⟫_ℂ = 1) :
    ‖∑ a ∈ s, c a • ψ a‖ ^ 2 = ∑ a ∈ s, ‖c a‖ ^ 2 := by
  have h : ⟪∑ a ∈ s, c a • ψ a, ∑ a ∈ s, c a • ψ a⟫_ℂ = ∑ a ∈ s, ((‖c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, hn a ha, mul_one, Complex.conj_mul',
        Complex.ofReal_pow]
    · intro b hb hba
      rw [inner_smul_left, inner_smul_right, horth a ha b hb (Ne.symm hba), mul_zero, mul_zero]
    · intro h; exact absurd ha h
  have h2 := congrArg RCLike.re h
  rw [inner_self_eq_norm_sq, map_sum] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun a _ => Complex.ofReal_re _

/-! ### The coordinates of Table 1 -/

/-- `φ_a` for a coordinate `a`. -/
abbrev ph (a : Fin M.grid.rs × Fin M.grid.c) : M.grid.E := M.grid.phi a.1 a.2

/-- Copy-head coordinates: `j = 0`, `i < d`. -/
def IsCopyCoord (a : Fin M.grid.rs × Fin M.grid.c) : Prop :=
  (a.1 : ℕ) % M.d = 0 ∧ (a.2 : ℕ) < M.d

instance : DecidablePred M.IsCopyCoord := fun _ => by unfold IsCopyCoord; infer_instance

/-- The rows (2), (3), (6, `i ≥ d`) of Table 1. -/
def InA (a : Fin M.grid.rs × Fin M.grid.c) : Prop :=
  ((a.1 : ℕ) % M.d + 1 < M.d ∧ M.d ≤ (a.2 : ℕ) + (a.1 : ℕ) % M.d) ∨
  (1 ≤ (a.1 : ℕ) % M.d ∧ (a.2 : ℕ) + (a.1 : ℕ) % M.d + 1 < M.d) ∨
  ((a.1 : ℕ) % M.d + 1 = M.d ∧ (a.1 : ℕ) / M.d + 1 < M.NG ∧ M.d ≤ (a.2 : ℕ))

instance : DecidablePred M.InA := fun _ => by unfold InA; infer_instance

/-- The set `A` of coordinates of the rows (2), (3), (6, `i ≥ d`). -/
def setA : Finset (Fin M.grid.rs × Fin M.grid.c) := Finset.univ.filter M.InA

/-- The coordinate projection `P_A x = Σ_{a ∈ A} x_a φ_a`. -/
def PA : M.grid.E →L[ℂ] M.grid.E :=
  ∑ a ∈ M.setA, (EuclideanSpace.proj a).smulRight (M.ph a)

lemma PA_apply (x : M.grid.E) : M.PA x = ∑ a ∈ M.setA, x a • M.ph a := by
  rw [PA, ContinuousLinearMap.sum_apply]
  rfl

lemma ph_apply (a b : Fin M.grid.rs × Fin M.grid.c) : M.ph a b = if b = a then 1 else 0 := by
  simp only [ph, M.grid.phi_fin a, PiLp.single_apply]

lemma PA_ph (b : Fin M.grid.rs × Fin M.grid.c) : M.PA (M.ph b) = if M.InA b then M.ph b else 0 := by
  rw [PA_apply]
  simp only [ph_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [setA, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `Y = S^P ∘ P_A` (paper: "Define `Y` by the third column"). -/
def Y : M.grid.E →L[ℂ] M.grid.E := (M.grid.S ^ M.grid.c) ∘L M.PA

/-- `Z_c = Σ_g c_g J_g t J_g^*`. -/
def Zc : M.grid.E →L[ℂ] M.grid.E :=
  ∑ g ∈ Finset.range M.NG, M.cg g • (M.Jg g ∘L M.t ∘L ContinuousLinearMap.adjoint (M.Jg g))

/-- `Q_c = Σ_g J_g J_g^*`, the projection onto the copy heads. -/
def Qc : M.grid.E →L[ℂ] M.grid.E :=
  ∑ g ∈ Finset.range M.NG, M.Jg g ∘L ContinuousLinearMap.adjoint (M.Jg g)

/-! ### Decomposing a coordinate -/

lemma coord_decomp (a : Fin M.grid.rs × Fin M.grid.c) :
    ∃ g j, g < M.NG ∧ j < M.d ∧ (a.1 : ℕ) = g * M.d + j :=
  M.row_decomp a.1.2

lemma adjoint_Jg_phi_of_not {g r i : ℕ} (h : r ≠ g * M.d ∨ M.d ≤ i) :
    ContinuousLinearMap.adjoint (M.Jg g) (M.grid.phi r i) = 0 :=
  M.grid.adjoint_J_phi (by simpa [eq_comm] using h) _

lemma adjoint_Jg_ph_of_not_copy {a : Fin M.grid.rs × Fin M.grid.c} (ha : ¬ M.IsCopyCoord a)
    (g : ℕ) : ContinuousLinearMap.adjoint (M.Jg g) (M.ph a) = 0 := by
  refine M.adjoint_Jg_phi_of_not ?_
  by_cases h : (a.1 : ℕ) = g * M.d
  · right
    by_contra h2
    exact ha ⟨by rw [h]; simp, by omega⟩
  · left; exact h

lemma Qc_ph_of_not_copy {a : Fin M.grid.rs × Fin M.grid.c} (ha : ¬ M.IsCopyCoord a) :
    M.Qc (M.ph a) = 0 := by
  rw [Qc, ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero fun g _ => by
    rw [ContinuousLinearMap.comp_apply, M.adjoint_Jg_ph_of_not_copy ha, map_zero]

lemma Qc_Jg {g : ℕ} (hg : g < M.NG) (v : K) : M.Qc (M.Jg g v) = M.Jg g v := by
  rw [Qc, ContinuousLinearMap.sum_apply, Finset.sum_eq_single g]
  · rw [ContinuousLinearMap.comp_apply, M.adjoint_Jg_Jg hg]
  · intro g' _ hg'
    rw [ContinuousLinearMap.comp_apply, M.adjoint_Jg_Jg_of_ne (Ne.symm hg'), map_zero]
  · intro h; exact absurd (Finset.mem_range.2 hg) h

lemma Qc_ph_of_copy {a : Fin M.grid.rs × Fin M.grid.c} (ha : M.IsCopyCoord a) :
    M.Qc (M.ph a) = M.ph a := by
  obtain ⟨g, j, hg, hj, ha1⟩ := M.coord_decomp a
  have hj0 : j = 0 := by
    have := ha.1; rw [ha1, M.row_mod hj] at this; exact this
  subst hj0
  obtain ⟨v, hv⟩ := M.grid.phi_eq_J (r := g * M.d) (show (a.2 : ℕ) < M.grid.d from ha.2) (M.U g)
  have : M.ph a = M.Jg g v := by rw [ph, ha1, add_zero, ← hv]; rfl
  rw [this, M.Qc_Jg hg]

lemma Zc_Jg {g : ℕ} (hg : g < M.NG) (v : K) : M.Zc (M.Jg g v) = M.cg g • M.Jg g (M.t v) := by
  rw [Zc, ContinuousLinearMap.sum_apply, Finset.sum_eq_single g]
  · rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, M.adjoint_Jg_Jg hg]
  · intro g' _ hg'
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, M.adjoint_Jg_Jg_of_ne (Ne.symm hg'), map_zero, map_zero,
      smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hg) h

lemma Zc_ph_of_not_copy {a : Fin M.grid.rs × Fin M.grid.c} (ha : ¬ M.IsCopyCoord a) :
    M.Zc (M.ph a) = 0 := by
  rw [Zc, ContinuousLinearMap.sum_apply]
  exact Finset.sum_eq_zero fun g _ => by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, M.adjoint_Jg_ph_of_not_copy ha, map_zero, map_zero,
      smul_zero]

lemma not_copy_of_InA {a : Fin M.grid.rs × Fin M.grid.c} (ha : M.InA a) : ¬ M.IsCopyCoord a := by
  rintro ⟨h1, h2⟩
  unfold InA at ha
  rw [h1] at ha
  omega

lemma PA_Jg (g : ℕ) (v : K) : M.PA (M.Jg g v) = 0 := by
  rw [PA_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hA : M.InA a := (Finset.mem_filter.1 ha).2
  have h0 : (M.Jg g v) a = 0 := by
    rw [← M.grid.inner_phi_left a.1.2 a.2.2, ← ContinuousLinearMap.adjoint_inner_left]
    erw [M.adjoint_Jg_ph_of_not_copy (M.not_copy_of_InA hA) g]
    rw [inner_zero_left]
  rw [h0, zero_smul]

/-! ### Table 1: the action of `S^P` on the coordinates -/

section Table

variable {τ : ℝ}

lemma gamma_row {g j : ℕ} (hj : j < M.d) : M.grid.γ (g * M.d + j) = M.u ^ 2 * M.s g := by
  rw [grid_γ, M.row_div hj]

/-- Rows (2): gaps inside a group. -/
lemma SP_phi_2 {g j i : ℕ} (hg : g < M.NG) (hj : j + 1 < M.d) (hij : M.d ≤ i + j) (hi : i < M.P) :
    (M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i) = M.grid.phi (g * M.d + j + 1) i := by
  rw [M.grid.rowShift_gap (M.row_lt hg (by omega)) (by rw [M.n_row (by omega)]; omega) hi,
    add_assoc, M.chain_gap hg hj (by omega) hi, M.gamma_row (by omega), grid_ρ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (mul_pos (mul_pos (pow_pos M.u_pos 2)
      (M.s_pos g hg)) (pow_pos M.rho_pos i)).ne'), one_smul]

/-- Rows (3): interiors of recursion heads. -/
lemma SP_phi_3 {g j i : ℕ} (hg : g < M.NG) (hj0 : 1 ≤ j) (hij : i + j + 1 < M.d) :
    (M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i) = M.grid.phi (g * M.d + j + 1) i := by
  rw [M.grid.rowShift_recur (M.row_lt hg (by omega)) (M.head_recur hj0 (by omega))
    (show i < M.d - j by omega)]
  have hrec := M.chain_recur hg (show 1 ≤ j + 1 by omega) (show i + (j + 1) < M.d by omega)
  rw [show g * M.d + (j + 1) - 1 = g * M.d + j by omega] at hrec
  rw [add_assoc, hrec]
  simp only [grid_ℓ, Finset.sum_range_succ, Finset.sum_range_zero, coeff_C_mul, coeff_X_zero,
    coeff_X_one, mul_zero, zero_smul, zero_add, mul_one, zero_add]
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀
    (by exact_mod_cast (mul_pos M.u_pos (M.s_pos g hg)).ne'), one_smul]

/-- Rows (6) with `i ≥ d`: gap of the last row of group `g < G` above the gap of group `g+1`. -/
lemma SP_phi_6A {g j i : ℕ} (hg : g + 1 < M.NG) (hj : j + 1 = M.d) (hi : M.d ≤ i)
    (hiP : i < M.P) :
    (M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i) =
      ((M.s (g + 1) / M.s g : ℝ) : ℂ) • M.grid.phi (g * M.d + j + 1) i := by
  have hs := M.s_pos g (by omega)
  have hs1 := M.s_pos (g + 1) hg
  rw [M.grid.rowShift_gap (M.row_lt (by omega) (by omega)) (by rw [M.n_row (by omega)]; omega) hiP,
    M.gamma_row (by omega), grid_ρ,
    show g * M.d + j + 1 = (g + 1) * M.d + 0 by rw [add_assoc, hj]; ring,
    M.chain_gap hg M.d_pos (by omega) hiP, smul_smul]
  congr 1
  have hρ : (M.ρ : ℂ) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast M.rho_pos.ne')
  have hu : (M.u : ℂ) ≠ 0 := by exact_mod_cast M.u_pos.ne'
  have hsC : (M.s g : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp

/-- Rows (4): last coordinate of a recursion head (not in the last row of the group). -/
lemma SP_phi_4 (_hτ : 0 ≤ τ) (hρd : M.ρ ^ M.d ≤ 1 + τ) {g j i : ℕ} (hg : g < M.NG) (hj0 : 1 ≤ j)
    (hj : j + 1 < M.d) (hij : i + j + 1 = M.d) :
    ‖(M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i)‖ ≤ (1 + τ) * (1 + M.lam) * M.u := by
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hP := M.P_ge
  rw [M.grid.rowShift_recur (M.row_lt hg (by omega)) (M.head_recur hj0 (by omega))
    (show i < M.d - j by omega)]
  simp only [grid_ℓ, Finset.sum_range_succ, Finset.sum_range_zero, coeff_C_mul, coeff_X_zero,
    coeff_X_one, mul_zero, zero_smul, zero_add, mul_one]
  rw [show g * M.d + j + 1 = g * M.d + (j + 1) by ring,
    M.chain_gap hg (show j + 1 < M.d by omega) (by omega) (by omega),
    M.chain_gap hg (show j < M.d by omega) (by omega) (show i + 1 < M.P by omega)]
  have hρ1 : M.ρ ^ i ≤ 1 + τ := M.rho_pow_le hρd (by omega)
  have hρ2 : M.ρ ^ (i + 1) ≤ 1 + τ := M.rho_pow_le hρd (by omega)
  have hn1 : ‖(((M.u ^ 2 * M.s g * M.ρ ^ i : ℝ) : ℂ) • M.grid.phi (g * M.d + (j + 1)) i)‖ ≤
      M.u ^ 2 * M.s g * (1 + τ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by have := M.rho_pos; positivity)]
    calc _ ≤ M.u ^ 2 * M.s g * M.ρ ^ i * 1 :=
          mul_le_mul_of_nonneg_left (M.grid.norm_phi_le _ _) (by have := M.rho_pos; positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have hn2 : ‖M.cg g • (((M.u ^ 2 * M.s g * M.ρ ^ (i + 1) : ℝ) : ℂ) •
      M.grid.phi (g * M.d + j) (i + 1))‖ ≤ M.lam * (M.u ^ 2 * M.s g * (1 + τ)) := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := M.rho_pos; positivity)]
    refine mul_le_mul (M.cg_le g hg) ?_ (by have := M.rho_pos; positivity)
      (by linarith [M.two_le_lam])
    calc _ ≤ M.u ^ 2 * M.s g * M.ρ ^ (i + 1) * 1 :=
          mul_le_mul_of_nonneg_left (M.grid.norm_phi_le _ _) (by have := M.rho_pos; positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hu hs),
    inv_mul_le_iff₀ (mul_pos hu hs)]
  calc _ ≤ M.u ^ 2 * M.s g * (1 + τ) + M.lam * (M.u ^ 2 * M.s g * (1 + τ)) :=
        (norm_sub_le _ _).trans (add_le_add hn1 hn2)
    _ = M.u * M.s g * ((1 + τ) * (1 + M.lam) * M.u) := by ring

/-- `‖h_{(g+1)d, i}‖ ≤ s_{g+1} κ' ≤ u³ s_g κ'` for `i < d`, or `= 0` past the last group. -/
lemma norm_chain_next_le {g i : ℕ} (hg : g < M.NG) (hi : i < M.d) :
    ‖M.grid.chain ((g + 1) * M.d) i‖ ≤ M.u ^ 3 * M.s g * M.isBlock.kappa' := by
  by_cases hg1 : g + 1 < M.NG
  · rw [M.chain_copy hg1 hi, norm_smul, M.norm_Jg hg1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (M.s_pos _ hg1)]
    exact mul_le_mul (M.s_succ_le hg1) (M.isBlock.norm_pow_apply_le_kappa' ⟨i, hi⟩)
      (norm_nonneg _) (mul_pos (pow_pos M.u_pos 3) (M.s_pos g hg)).le
  · rw [show g + 1 = M.NG by omega, M.chain_last, norm_zero]
    exact mul_nonneg (mul_pos (pow_pos M.u_pos 3) (M.s_pos g hg)).le M.kappa'_nonneg

/-- Row (5): last recursion coordinate of a group. -/
lemma SP_phi_5 (_hτ : 0 ≤ τ) (hρd : M.ρ ^ M.d ≤ 1 + τ) {g j : ℕ} (hg : g < M.NG) (hj0 : 1 ≤ j)
    (hj : j + 1 = M.d) :
    ‖(M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) 0)‖ ≤
      ((1 + τ) * M.lam + M.isBlock.kappa') * M.u := by
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hu1 := M.u_lt_one
  have hP := M.P_ge
  rw [M.grid.rowShift_recur (M.row_lt hg (by omega)) (M.head_recur hj0 (by omega))
    (show 0 < M.d - j by omega)]
  simp only [grid_ℓ, Finset.sum_range_succ, Finset.sum_range_zero, coeff_C_mul, coeff_X_zero,
    coeff_X_one, mul_zero, zero_smul, zero_add, mul_one]
  rw [show g * M.d + j + 1 = (g + 1) * M.d by rw [add_assoc, hj]; ring,
    M.chain_gap hg (show j < M.d by omega) (by omega) (show 0 + 1 < M.P by omega)]
  have hn1 := M.norm_chain_next_le hg (show 0 < M.d by omega)
  have hρ1 : M.ρ ^ (0 + 1) ≤ 1 + τ := M.rho_pow_le hρd (by omega)
  have hn2 : ‖M.cg g • (((M.u ^ 2 * M.s g * M.ρ ^ (0 + 1) : ℝ) : ℂ) •
      M.grid.phi (g * M.d + j) (0 + 1))‖ ≤ M.lam * (M.u ^ 2 * M.s g * (1 + τ)) := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := M.rho_pos; positivity)]
    refine mul_le_mul (M.cg_le g hg) ?_ (by have := M.rho_pos; positivity)
      (by linarith [M.two_le_lam])
    calc _ ≤ M.u ^ 2 * M.s g * M.ρ ^ (0 + 1) * 1 :=
          mul_le_mul_of_nonneg_left (M.grid.norm_phi_le _ _) (by have := M.rho_pos; positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hρ1 (by positivity)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hu hs),
    inv_mul_le_iff₀ (mul_pos hu hs)]
  have hκ := M.kappa'_nonneg
  calc _ ≤ M.u ^ 3 * M.s g * M.isBlock.kappa' + M.lam * (M.u ^ 2 * M.s g * (1 + τ)) :=
        (norm_sub_le _ _).trans (add_le_add hn1 hn2)
    _ ≤ M.u ^ 2 * M.s g * M.isBlock.kappa' + M.lam * (M.u ^ 2 * M.s g * (1 + τ)) := by
        have : M.u ^ 3 ≤ M.u ^ 2 := pow_le_pow_of_le_one hu.le hu1.le (by norm_num)
        gcongr
    _ = M.u * M.s g * (((1 + τ) * M.lam + M.isBlock.kappa') * M.u) := by ring

/-- Row (6) with `1 ≤ i < d`: gap of the last row of group `g < G` above the copy head `J_{g+1}`. -/
lemma SP_phi_6 {g j i : ℕ} (hg : g < M.NG) (hj : j + 1 = M.d) (hi1 : 1 ≤ i) (hi : i < M.d) :
    ‖(M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i)‖ ≤ M.isBlock.kappa' * M.u := by
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hP := M.P_ge
  rw [M.grid.rowShift_gap (M.row_lt hg (by omega)) (by rw [M.n_row (by omega)]; omega)
    (show i < M.grid.c by simp; omega), M.gamma_row (by omega), grid_ρ,
    show g * M.d + j + 1 = (g + 1) * M.d by rw [add_assoc, hj]; ring]
  have hn := M.norm_chain_next_le hg hi
  have hρ : 1 ≤ M.ρ ^ i := one_le_pow₀ M.one_lt_ρ.le
  have hpos : 0 < M.u ^ 2 * M.s g * M.ρ ^ i := by have := M.rho_pos; positivity
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_le_iff₀ hpos]
  have hκ := M.kappa'_nonneg
  calc _ ≤ M.u ^ 3 * M.s g * M.isBlock.kappa' := hn
    _ ≤ M.u ^ 2 * M.s g * M.ρ ^ i * (M.isBlock.kappa' * M.u) := by
        have : M.u ^ 3 * M.s g * M.isBlock.kappa' =
            M.u ^ 2 * M.s g * 1 * (M.isBlock.kappa' * M.u) := by ring
        rw [this]
        gcongr

/-- Row (7): gap of the last row of the last group. -/
lemma SP_phi_7 {g j i : ℕ} (hg : g + 1 = M.NG) (hj : j + 1 = M.d) (hi1 : 1 ≤ i) (hiP : i < M.P) :
    (M.grid.S ^ M.grid.c) (M.grid.phi (g * M.d + j) i) = 0 := by
  rw [M.grid.rowShift_gap (M.row_lt (by omega) (by omega)) (by rw [M.n_row (by omega)]; omega) hiP,
    show g * M.d + j + 1 = M.NG * M.d by rw [add_assoc, hj, ← hg]; ring, M.chain_last, smul_zero]

/-! ### Collecting the table -/

/-- On `A`, `S^P φ_a = w_a φ_{a↓}` with `0 ≤ w_a ≤ 1`. -/
lemma SP_ph_of_InA {a : Fin M.grid.rs × Fin M.grid.c} (ha : M.InA a) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ (M.grid.S ^ M.grid.c) (M.ph a) =
      (w : ℂ) • M.grid.phi ((a.1 : ℕ) + 1) a.2 ∧ (a.1 : ℕ) + 1 < M.grid.rs := by
  obtain ⟨g, j, hg, hj, ha1⟩ := M.coord_decomp a
  have hiP : (a.2 : ℕ) < M.P := a.2.2
  unfold InA at ha
  rw [ha1, M.row_mod hj, M.row_div hj] at ha
  simp only [ph]
  rw [ha1]
  rcases ha with h | h | h
  · exact ⟨1, zero_le_one, le_rfl, by rw [M.SP_phi_2 hg h.1 h.2 hiP]; simp,
      by have := M.row_lt hg (show j + 1 < M.d from h.1); omega⟩
  · exact ⟨1, zero_le_one, le_rfl, by rw [M.SP_phi_3 hg h.1 h.2]; simp,
      by have := M.row_lt hg (show j + 1 < M.d by omega); omega⟩
  · have hs := M.s_pos g hg
    have hs1 := M.s_pos (g + 1) h.2.1
    refine ⟨M.s (g + 1) / M.s g, div_nonneg hs1.le hs.le, ?_, M.SP_phi_6A h.2.1 h.1 h.2.2 hiP, ?_⟩
    · rw [div_le_one hs]
      have := M.s_succ_le h.2.1
      have : M.u ^ 3 ≤ 1 := pow_le_one₀ M.u_pos.le M.u_lt_one.le
      nlinarith
    · have := M.row_lt h.2.1 M.d_pos
      rw [show g * M.d + j + 1 = (g + 1) * M.d + 0 by rw [add_assoc, h.1]; ring]
      exact this

/-- Off the copy heads and off `A`: `‖S^P φ_a‖ ≤ b` if `i < d`, and `S^P φ_a = 0` if `i ≥ d`. -/
lemma SP_ph_bad (hτ : 0 ≤ τ) (hρd : M.ρ ^ M.d ≤ 1 + τ) {a : Fin M.grid.rs × Fin M.grid.c}
    (hc : ¬ M.IsCopyCoord a) (hA : ¬ M.InA a) :
    ‖(M.grid.S ^ M.grid.c) (M.ph a)‖ ≤
      if (a.2 : ℕ) < M.d then ((1 + τ) * (1 + M.lam) + M.isBlock.kappa') * M.u else 0 := by
  obtain ⟨g, j, hg, hj, ha1⟩ := M.coord_decomp a
  have hiP : (a.2 : ℕ) < M.P := a.2.2
  unfold InA at hA
  unfold IsCopyCoord at hc
  simp only [ha1, M.row_mod hj, M.row_div hj] at hA hc
  simp only [ph]
  rw [ha1]
  set i := (a.2 : ℕ) with hi_def
  have hu := M.u_pos
  have hκ := M.kappa'_nonneg
  have hlam : 0 ≤ M.lam := by linarith [M.two_le_lam]
  have hb : 0 ≤ ((1 + τ) * (1 + M.lam) + M.isBlock.kappa') * M.u := by positivity
  by_cases hj1 : j + 1 < M.d
  · -- then `j ≥ 1` and `i + j + 1 = d`: row (4)
    have h4 : 1 ≤ j ∧ i + j + 1 = M.d := by omega
    rw [if_pos (by omega)]
    refine (M.SP_phi_4 hτ hρd hg h4.1 hj1 h4.2).trans ?_
    nlinarith
  · have hjd : j + 1 = M.d := by omega
    by_cases hi0 : i = 0
    · -- row (5)
      have hj0 : 1 ≤ j := by
        by_contra h; exact hc ⟨by omega, by omega⟩
      rw [if_pos (by omega)]
      have := M.SP_phi_5 hτ hρd hg hj0 hjd
      rw [hi0]
      refine this.trans ?_
      have : (1 + τ) * M.lam ≤ (1 + τ) * (1 + M.lam) := by nlinarith
      nlinarith
    · by_cases hg1 : g + 1 < M.NG
      · -- row (6), `i < d`
        have hid : i < M.d := by omega
        rw [if_pos hid]
        refine (M.SP_phi_6 hg hjd (by omega) hid).trans ?_
        have : 0 ≤ (1 + τ) * (1 + M.lam) * M.u := by positivity
        nlinarith
      · -- row (7)
        rw [M.SP_phi_7 (by omega) hjd (by omega) hiP, norm_zero]
        split_ifs <;> [exact hb; exact le_rfl]

/-- Row (1): `‖(S^P J_g − c_g J_g t) t^k e‖ ≤ (3+κ')u`. -/
lemma SP_copy_le (hτ1 : τ ≤ 1) (hρd : M.ρ ^ M.d ≤ 1 + τ) {g k : ℕ} (hg : g < M.NG) (hk : k < M.d) :
    ‖(M.grid.S ^ M.grid.c) (M.Jg g ((M.t ^ k) M.e)) - M.cg g • M.Jg g (M.t ((M.t ^ k) M.e))‖ ≤
      (3 + M.isBlock.kappa') * M.u := by
  have hs := M.s_pos g hg
  have hu := M.u_pos
  have hu1 := M.u_lt_one
  have hκ := M.kappa'_nonneg
  have hP := M.P_ge
  have hsC : (M.s g : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcopy : (M.grid.S ^ M.grid.c) (M.Jg g ((M.t ^ k) M.e)) =
      (M.s g : ℂ)⁻¹ • M.grid.chain (g * M.d + 1) k := by
    have := M.grid.rowShift_copy (M.row_lt hg M.d_pos) (M.head_copy g) (show k < M.grid.d from hk)
    simpa [Jg] using this
  have htk : M.t ((M.t ^ k) M.e) = (M.t ^ (k + 1)) M.e := by
    rw [pow_succ', ContinuousLinearMap.mul_apply]
  rw [hcopy, htk]
  by_cases hd : 2 ≤ M.d
  · by_cases hk1 : k + 1 < M.d
    · -- `S^P J_g t^k e = c_g J_g t^{k+1} e + u φ`
      rw [M.chain_recur hg le_rfl (show k + 1 < M.d by omega),
        show g * M.d + 1 - 1 = g * M.d by omega, M.chain_copy hg hk1]
      rw [smul_add, smul_comm (M.s g : ℂ)⁻¹ (M.cg g), smul_smul (M.s g : ℂ)⁻¹ (M.s g : ℂ),
        inv_mul_cancel₀ hsC, one_smul, add_sub_cancel_left, smul_smul, norm_smul]
      have : ‖(M.s g : ℂ)⁻¹ * ((M.u * M.s g : ℝ) : ℂ)‖ = M.u := by
        rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (mul_pos hu hs)]
        field_simp
      rw [this]
      calc M.u * ‖M.grid.phi (g * M.d + 1) k‖ ≤ M.u * 1 :=
            mul_le_mul_of_nonneg_left (M.grid.norm_phi_le _ _) hu.le
        _ ≤ (3 + M.isBlock.kappa') * M.u := by nlinarith
    · -- `k = d − 1`: a gap vector of norm `≤ (1+τ)u² ≤ 2u`; `t^d e = 0`
      have hkd : k + 1 = M.d := by omega
      rw [M.chain_gap hg (show 1 < M.d by omega) (by omega) (by omega), hkd,
        M.isBlock.pow_apply_eq_zero le_rfl, map_zero, smul_zero, sub_zero, smul_smul, norm_smul]
      have hρk : M.ρ ^ k ≤ 1 + τ := M.rho_pow_le hρd (by omega)
      have h1 : ‖(M.s g : ℂ)⁻¹ * ((M.u ^ 2 * M.s g * M.ρ ^ k : ℝ) : ℂ)‖ = M.u ^ 2 * M.ρ ^ k := by
        have := pow_pos M.rho_pos k
        rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hs,
          abs_of_pos (mul_pos (mul_pos (pow_pos hu 2) hs) (pow_pos M.rho_pos k))]
        field_simp
      rw [h1]
      calc M.u ^ 2 * M.ρ ^ k * ‖M.grid.phi (g * M.d + 1) k‖ ≤ M.u ^ 2 * (1 + τ) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hρk (by positivity))
              (M.grid.norm_phi_le _ _) (norm_nonneg _)
              (mul_nonneg (by positivity) ((pow_pos M.rho_pos k).trans_le hρk).le)
        _ ≤ (3 + M.isBlock.kappa') * M.u := by nlinarith
  · -- `d = 1`: `S^P J_g e = (s_{g+1}/s_g) J_{g+1} e` or `0`, and `t e = 0`
    have hd1 : M.d = 1 := by have := M.d_pos; omega
    have hk0 : k = 0 := by omega
    subst hk0
    rw [show (0 + 1 : ℕ) = M.d from hd1.symm, M.isBlock.pow_apply_eq_zero le_rfl, map_zero,
      smul_zero, sub_zero, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      show g * M.d + 1 = (g + 1) * M.d by rw [hd1]; ring, inv_mul_le_iff₀ hs]
    refine (M.norm_chain_next_le hg (by omega)).trans ?_
    have : M.u ^ 3 ≤ M.u := by
      have : M.u ^ 2 ≤ 1 := pow_le_one₀ hu.le hu1.le
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right this (mul_nonneg hs.le hκ)
    nlinarith

end Table

/-! ### Lemma 4.4 (c) -/

/-- `C_2 = 2κ(3+κ') + 2d²[(1+τ)(1+λ) + κ']`. -/
def C2 (τ : ℝ) : ℝ :=
  2 * M.isBlock.kappa * (3 + M.isBlock.kappa') +
    2 * (M.d : ℝ) ^ 2 * ((1 + τ) * (1 + M.lam) + M.isBlock.kappa')

lemma norm_Y_le : ‖M.Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  -- `Y x = Σ_{a ∈ A} (x_a w_a) φ_{a↓}`
  choose! w hw0 hw1 hw hrs using fun a (ha : M.InA a) => M.SP_ph_of_InA ha
  have hYx : M.Y x = ∑ a ∈ M.setA, (x a * (w a : ℂ)) • M.grid.phi ((a.1 : ℕ) + 1) a.2 := by
    rw [Y, ContinuousLinearMap.comp_apply, PA_apply, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, hw a (Finset.mem_filter.1 ha).2, smul_smul]
  have hsq : ‖M.Y x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hYx, norm_sq_sum_orth]
    · calc ∑ a ∈ M.setA, ‖x a * (w a : ℂ)‖ ^ 2 ≤ ∑ a ∈ M.setA, ‖x a‖ ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hA := (Finset.mem_filter.1 ha).2
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 a hA)]
            have hw2 : (w a) ^ 2 ≤ 1 := pow_le_one₀ (hw0 a hA) (hw1 a hA)
            calc (‖x a‖ * w a) ^ 2 = ‖x a‖ ^ 2 * (w a) ^ 2 := mul_pow _ _ _
              _ ≤ ‖x a‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
              _ = ‖x a‖ ^ 2 := mul_one _
        _ ≤ ∑ a, ‖x a‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        _ = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
    · intro a ha b hb hab
      refine M.grid.inner_phi_phi_of_ne ?_
      by_contra h
      push Not at h
      exact hab (Prod.ext (Fin.ext (by omega)) (Fin.ext h.2))
    · intro a ha
      exact M.grid.inner_phi_self (hrs a (Finset.mem_filter.1 ha).2) a.2.2
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- `(S^P − Z_c − Y) J_g = S^P J_g − c_g J_g t`. -/
lemma X_Jg {g : ℕ} (hg : g < M.NG) (v : K) :
    ((M.grid.S ^ M.grid.c) - M.Zc - M.Y) (M.Jg g v) =
      (M.grid.S ^ M.grid.c) (M.Jg g v) - M.cg g • M.Jg g (M.t v) := by
  simp only [ContinuousLinearMap.sub_apply, M.Zc_Jg hg, Y, ContinuousLinearMap.comp_apply,
    M.PA_Jg, map_zero, sub_zero]

/-- **Lemma 4.4 (c)**: `Y = S^P ∘ P_A` satisfies `‖Y‖ ≤ 1` and `‖S^P − Z_c − Y‖ ≤ (G/2) C_2 u`. -/
theorem longPower {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hρd : M.ρ ^ M.d ≤ 1 + τ) :
    ‖M.Y‖ ≤ 1 ∧ ‖M.grid.S ^ M.P - M.Zc - M.Y‖ ≤ (M.NG / 2 : ℝ) * M.C2 τ * M.u := by
  refine ⟨M.norm_Y_le, ?_⟩
  set X := M.grid.S ^ M.grid.c - M.Zc - M.Y with hX
  change ‖X‖ ≤ _
  clear_value X
  have hκ := M.isBlock.kappa_nonneg
  have hκ' := M.kappa'_nonneg
  have hu := M.u_pos
  have hlam : 0 ≤ M.lam := by linarith [M.two_le_lam]
  set b := ((1 + τ) * (1 + M.lam) + M.isBlock.kappa') * M.u with hb_def
  have hb : 0 ≤ b := by positivity
  -- the copy part
  have hXJ : ∀ g < M.NG, ‖X ∘L M.Jg g‖ ≤ M.isBlock.kappa * ((3 + M.isBlock.kappa') * M.u) := by
    intro g hg
    refine M.isBlock.opNorm_le_kappa_mul _ fun k => ?_
    rw [ContinuousLinearMap.comp_apply, hX, M.X_Jg hg]
    exact M.SP_copy_le hτ1 hρd hg k.2
  have h1 : ‖X ∘L M.Qc‖ ≤ M.NG * (M.isBlock.kappa * ((3 + M.isBlock.kappa') * M.u)) := by
    rw [Qc, ContinuousLinearMap.comp_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ g ∈ Finset.range M.NG, ‖X ∘L (M.Jg g ∘L ContinuousLinearMap.adjoint (M.Jg g))‖
        ≤ ∑ g ∈ Finset.range M.NG, M.isBlock.kappa * ((3 + M.isBlock.kappa') * M.u) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rw [← ContinuousLinearMap.comp_assoc]
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [ContinuousLinearMap.adjoint.norm_map]
          calc ‖X ∘L M.Jg g‖ * ‖M.Jg g‖ ≤ (M.isBlock.kappa * ((3 + M.isBlock.kappa') * M.u)) * 1 :=
                mul_le_mul (hXJ g (Finset.mem_range.1 hg)) (M.opNorm_Jg_le (Finset.mem_range.1 hg))
                  (norm_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- the rest
  have h2 : ‖X ∘L (1 - M.Qc)‖ ≤ ((M.NG * M.d : ℕ) : ℝ) * M.d * b := by
    refine (opNorm_le_sum_phi _).trans ?_
    calc ∑ a : Fin M.grid.rs × Fin M.grid.c, ‖(X ∘L (1 - M.Qc)) (M.grid.phi a.1 a.2)‖
        ≤ ∑ a : Fin M.grid.rs × Fin M.grid.c, (if (a.2 : ℕ) < M.d then b else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1q : (1 - M.Qc) (M.grid.phi a.1 a.2) =
              M.grid.phi a.1 a.2 - M.Qc (M.grid.phi a.1 a.2) := by
            rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
          rw [ContinuousLinearMap.comp_apply, h1q]
          by_cases hc : M.IsCopyCoord a
          · rw [show M.grid.phi a.1 a.2 = M.ph a from rfl, M.Qc_ph_of_copy hc, sub_self, map_zero,
              norm_zero]
            split_ifs <;> [exact hb; exact le_rfl]
          · rw [show M.grid.phi a.1 a.2 = M.ph a from rfl, M.Qc_ph_of_not_copy hc, sub_zero]
            simp only [hX, ContinuousLinearMap.sub_apply, M.Zc_ph_of_not_copy hc, sub_zero, Y,
              ContinuousLinearMap.comp_apply, PA_ph]
            by_cases hA : M.InA a
            · rw [if_pos hA, sub_self, norm_zero]
              split_ifs <;> [exact hb; exact le_rfl]
            · rw [if_neg hA, map_zero, sub_zero]
              exact M.SP_ph_bad hτ hρd hc hA
      _ = ((M.NG * M.d : ℕ) : ℝ) * M.d * b := by
          have hinner : ∑ i : Fin M.grid.c, (if (i : ℕ) < M.d then b else 0) = M.d * b := by
            rw [Fin.sum_univ_eq_sum_range (fun i => if i < M.d then b else 0)]
            obtain ⟨m, hm⟩ : ∃ m, M.grid.c = M.d + m :=
              ⟨M.P - M.d, by simp; have := M.P_ge; omega⟩
            rw [hm, Finset.sum_range_add]
            rw [Finset.sum_congr rfl (g := fun _ => b) (fun i hi => if_pos (Finset.mem_range.1 hi)),
              Finset.sum_congr rfl (g := fun _ => (0 : ℝ)) (fun i _ => if_neg (by omega))]
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_zero, add_zero]
          rw [Fintype.sum_prod_type]
          simp only [hinner, Finset.sum_const, nsmul_eq_mul]
          rw [Finset.card_univ, Fintype.card_fin, grid_rs]
          push_cast
          ring
  have hsplit : X = X ∘L M.Qc + X ∘L (1 - M.Qc) := by
    ext1 x
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_sub, add_sub_cancel]
  calc ‖X‖ = ‖X ∘L M.Qc + X ∘L (1 - M.Qc)‖ := by rw [← hsplit]
    _ ≤ ‖X ∘L M.Qc‖ + ‖X ∘L (1 - M.Qc)‖ := norm_add_le _ _
    _ ≤ M.NG * (M.isBlock.kappa * ((3 + M.isBlock.kappa') * M.u)) +
        ((M.NG * M.d : ℕ) : ℝ) * M.d * b := add_le_add h1 h2
    _ = (M.NG / 2 : ℝ) * M.C2 τ * M.u := by rw [hb_def, C2]; push_cast; ring

/-- **Lemma 4.4 (c)**, last assertion: if `(G/2) C_2 u ≤ 1`, then `‖S^P − Z_c‖ ≤ 2`. -/
theorem norm_SP_sub_Zc_le {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hρd : M.ρ ^ M.d ≤ 1 + τ)
    (hC2 : (M.NG / 2 : ℝ) * M.C2 τ * M.u ≤ 1) : ‖M.grid.S ^ M.P - M.Zc‖ ≤ 2 := by
  obtain ⟨hY, hX⟩ := M.longPower hτ hτ1 hρd
  calc ‖M.grid.S ^ M.P - M.Zc‖ = ‖(M.grid.S ^ M.P - M.Zc - M.Y) + M.Y‖ := by rw [sub_add_cancel]
    _ ≤ ‖M.grid.S ^ M.P - M.Zc - M.Y‖ + ‖M.Y‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (hX.trans hC2) hY
    _ = 2 := by norm_num

end MGData

end Gadget

end InvSubset
