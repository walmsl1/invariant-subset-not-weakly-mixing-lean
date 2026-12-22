/-
InvSubset/Gadget/Split.lean — Proposition 4.6 (d), splitting.

Paper labels: `prop:gadget` (Proposition 4.6), `eq:lownorm` (4.9), `eq:lowinter` (4.10),
 `eq:u` (4.15), `eq:sigma` (4.16).

Paper (`inverse_hyp.tex`), Proposition 4.6:

  "(d) Splitting. Put ϖ = (3B+2)/λ + ηB/2. Let θ > 0, and let p_± ∈ z²ℂ[z] be polynomials of degree
   less than d with |p_±|₁ ≤ θ and ‖p_±(t)‖ ≤ 1. There is g ∈ z²ℂ[z] of degree less than 3dP with
   |g|₁ ≤ 2θ/λ, ‖g(S)‖ ≤ 1, and
     ‖g(S) − J_+p_+(t)J_+^* − J_−p_−(t)J_−^*‖ ≤ 4θ[(B+1)ϖ + ηB]."

  Proof of (d) (which follows [BCNR, Proposition 3.1, Step 4]): "Put D_± = J_±t²J_±^*. […] Z² = D_+ + D_−;
   moreover DZ = D_+ − D_− […]. ‖Z‖ = ‖t‖ ≤ B […]. Hence ‖(S−D)Z‖ ≤ ηB by (b), and ‖λ^{-1}S^P − Z‖ ≤ 2/λ
   by (c). Finally ‖S‖ ≤ B+1 […]. Write L = λ^{-1}S^P for the moment. […]
     ‖L² − (D_+ + D_−)‖ ≤ (4B+2)/λ,   ‖SL − (D_+ − D_−)‖ ≤ (2B+2)/λ + ηB.
   Now ½(L² ± SL) = g_±(S), where g_±(z) = ½(λ^{-2}z^{2P} ± λ^{-1}z^{P+1}) is a polynomial divisible by z²
   with |g_±|₁ ≤ 1/λ […]. So the two estimates give ‖g_±(S) − D_±‖ ≤ ϖ.                       (4.16)
   […] write p_± = z²p̃_± […]
     ‖p̃_±(S)g_±(S) − J_±p_±(t)J_±^*‖ ≤ (B+1)θϖ + ηθB = θ[(B+1)ϖ + ηB].
   Let g_0 = p̃_+g_+ + p̃_−g_− and A_0 = J_+p_+(t)J_+^* + J_−p_−(t)J_−^*. […] Let g be the residue of g_0
   modulo z^{3dP}, divided by max{1, ‖g_0(S)‖}. […] ‖g(S) − g_0(S)‖ = max{‖g_0(S)‖ − 1, 0} ≤
   ‖g_0(S) − A_0‖, since ‖A_0‖ ≤ 1."

Letters: in the Lean proof and its comments the paper's `L` is `R`, its `g_±(S)` are `R_±` (`Rp`, `Rm`),
its polynomials `g_±` are `r_±` (`rp`, `rm`), and its `g_0(S)` is `G_0`; the group index `σ` is `g`.

Lean: `split_of_facts` assumes exactly the facts listed (the conclusions of (b) and (c)); `split`
derives them from (4.15). The paper's case distinction `d ≤ 2` (then `p_± = 0`) is not needed:
`‖t²‖ ≤ B` holds in all cases (`t² = 0` if `d ≤ 2`). `θ ≥ 0` suffices (DEVIATIONS, Gadget F7).
-/
import InvSubset.Gadget.Separation
import InvSubset.Gadget.Poly

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

namespace SepParams

variable (Q : SepParams K)

/-- `D_+ = J_+ t² J_+^*`. -/
def Dp : Q.E →L[ℂ] Q.E := Q.Jp ∘L (Q.t ^ 2) ∘L ContinuousLinearMap.adjoint Q.Jp
/-- `D_− = J_− t² J_−^*`. -/
def Dm : Q.E →L[ℂ] Q.E := Q.Jm ∘L (Q.t ^ 2) ∘L ContinuousLinearMap.adjoint Q.Jm

/-- `ϖ = (3B+2)/λ + ηB/2`. -/
def varpi (B η : ℝ) : ℝ := (3 * B + 2) / Q.lam + η * B / 2

lemma adj_p_p (v : K) : ContinuousLinearMap.adjoint Q.Jp (Q.Jp v) = v :=
  Q.mg.adjoint_Jg_Jg (by norm_num) v
lemma adj_m_m (v : K) : ContinuousLinearMap.adjoint Q.Jm (Q.Jm v) = v :=
  Q.mg.adjoint_Jg_Jg (by norm_num) v
lemma adj_p_m (v : K) : ContinuousLinearMap.adjoint Q.Jp (Q.Jm v) = 0 :=
  Q.mg.adjoint_Jg_Jg_of_ne (by norm_num) v
lemma adj_m_p (v : K) : ContinuousLinearMap.adjoint Q.Jm (Q.Jp v) = 0 :=
  Q.mg.adjoint_Jg_Jg_of_ne (by norm_num) v

/-- `Z² = D_+ + D_−` (orthogonality of `J_−K` and `J_+K`). -/
lemma Z_mul_Z : Q.Z * Q.Z = Q.Dp + Q.Dm := by
  ext1 x
  simp only [Z, Dp, Dm, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_sub, Q.adj_p_p, Q.adj_m_m,
    Q.adj_p_m, Q.adj_m_p, map_zero, sub_zero, zero_sub, map_neg, sub_neg_eq_add, pow_two]

/-- `D Z = D_+ − D_−` (by (a): `D J_± = J_± t`). -/
lemma D_mul_Z : Q.D * Q.Z = Q.Dp - Q.Dm := by
  have hp := DFunLike.congr_fun (Q.comparison (g := 1) (by norm_num)).1
  have hm := DFunLike.congr_fun (Q.comparison (g := 0) (by norm_num)).1
  ext1 x
  have hp' := hp (Q.t (ContinuousLinearMap.adjoint Q.Jp x))
  have hm' := hm (Q.t (ContinuousLinearMap.adjoint Q.Jm x))
  simp only [ContinuousLinearMap.comp_apply] at hp' hm'
  simp only [Z, Dp, Dm, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, map_sub, pow_two]
  erw [hp', hm']

/-- Two copies: if `‖A‖, ‖A'‖ ≤ b` then `‖J_+ A J_+^* + J_− A' J_−^*‖ ≤ b`. -/
lemma norm_two_copies_le (A A' : K →L[ℂ] K) {b : ℝ} (hb : 0 ≤ b) (hA : ‖A‖ ≤ b) (hA' : ‖A'‖ ≤ b) :
    ‖Q.Jp ∘L A ∘L ContinuousLinearMap.adjoint Q.Jp +
      Q.Jm ∘L A' ∘L ContinuousLinearMap.adjoint Q.Jm‖ ≤ b := by
  have h := Q.mg.norm_sum_Jg_le (fun g => if g = 0 then A' else if g = 1 then A else 0) hb
    (fun g _ => by split_ifs <;> simp [hA, hA', hb])
  simp only [mg_NG, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  simp only [show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, if_true, if_false, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero] at h
  rwa [add_comm] at h

/-- `‖Z‖ ≤ ‖t‖ ≤ B`. -/
lemma norm_Z_le {B : ℝ} (hB : ‖Q.t‖ ≤ B) : ‖Q.Z‖ ≤ B := by
  have h := Q.norm_two_copies_le Q.t (-Q.t) ((norm_nonneg _).trans hB) hB (by rwa [norm_neg])
  have : Q.Z = Q.Jp ∘L Q.t ∘L ContinuousLinearMap.adjoint Q.Jp +
      Q.Jm ∘L (-Q.t) ∘L ContinuousLinearMap.adjoint Q.Jm := by
    rw [Z, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, sub_eq_add_neg]
  rw [this]; exact h

lemma aeval_C_mul_X_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (a : ℂ) (n : ℕ) : aeval T (C a * X ^ n) = a • T ^ n := by
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-- One copy (BCNR Step 4): with `p = z² p̃`, `‖p̃(S)‖ ≤ (B+1)θ` by (4.9), and by (4.10)
`‖p̃(S) R_g − J_g p(t) J_g^*‖ ≤ (B+1)θϖ + ηθB` whenever `‖R_g − J_g t² J_g^*‖ ≤ ϖ`. -/
lemma copy_est {τ η B θ w : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hB1 : 1 + τ ≤ B)
    (hBt : ∀ k < Q.d, ‖Q.t ^ k‖ ≤ B) (hLP : MGData.LowPowersConcl Q.mg.grid τ η) (hθ : 0 ≤ θ)
    {g : ℕ} (hg : g < 2) {p : ℂ[X]}
    (hp : X ^ 2 ∣ p ∧ p.natDegree < Q.d ∧ l1 p ≤ θ ∧ ‖aeval Q.t p‖ ≤ 1)
    {Rq : Q.E →L[ℂ] Q.E}
    (hRq : ‖Rq - Q.mg.Jg g ∘L (Q.t ^ 2) ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g)‖ ≤ w) :
    ∃ pt : ℂ[X], p = X ^ 2 * pt ∧ l1 pt ≤ θ ∧
      ‖aeval Q.S pt * Rq - Q.mg.Jg g ∘L aeval Q.t p ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g)‖ ≤
        θ * ((B + 1) * w + η * B) := by
  have hd := Q.isBlock.1
  have hB0 : 0 ≤ B := by linarith [(norm_nonneg (Q.t ^ 0)).trans (hBt 0 hd)]
  have htd : Q.t ^ Q.d = 0 := Q.isBlock.2.2.1
  have ht2 : ‖Q.t ^ 2‖ ≤ B := norm_sq_le_of_block htd hB0 hBt
  have hw : 0 ≤ w := (norm_nonneg _).trans hRq
  obtain ⟨pt, hpt⟩ := hp.1
  have hl1 : l1 pt ≤ θ := by rw [← l1_X_pow_mul 2, ← hpt]; exact hp.2.2.1
  have hdeg : pt.natDegree < Q.d := by
    by_cases hp0 : p = 0
    · have : pt = 0 := by
        rw [hp0] at hpt
        exact (mul_eq_zero.1 hpt.symm).resolve_left (pow_ne_zero _ X_ne_zero)
      rw [this, natDegree_zero]; omega
    · exact (natDegree_le_of_dvd ⟨X ^ 2, by rw [hpt, mul_comm]⟩ hp0).trans_lt hp.2.1
  refine ⟨pt, hpt, hl1, ?_⟩
  have hptS : ‖aeval Q.S pt‖ ≤ (B + 1) * θ := by
    have h := (hLP.2 pt (by simpa using hdeg.le)).2.1
    have ht' : ‖aeval Q.mg.grid.t pt‖ ≤ B * l1 pt :=
      norm_aeval_le_mul_l1 Q.mg.grid.t (d := Q.d) (by simpa using hBt) hdeg
    have hl0 := Grid.l1_nonneg pt
    refine h.trans ?_
    have h2 : max ‖aeval Q.mg.grid.t pt‖ ((1 + τ) * l1 pt) ≤ B * l1 pt :=
      max_le ht' (mul_le_mul_of_nonneg_right hB1 hl0)
    have h3 : η * l1 pt ≤ 1 * l1 pt := mul_le_mul_of_nonneg_right hη1 hl0
    nlinarith
  have hint := (Q.lowInter hLP (g := g) (by omega) (p := pt) hdeg.le).1
  have hap : aeval Q.t p = aeval Q.t pt * Q.t ^ 2 := by
    rw [hpt, mul_comm (X ^ 2 : ℂ[X]) pt, map_mul, map_pow, aeval_X]
  have heq : aeval Q.S pt * Rq - Q.mg.Jg g ∘L aeval Q.t p ∘L
      ContinuousLinearMap.adjoint (Q.mg.Jg g) = aeval Q.S pt *
        (Rq - Q.mg.Jg g ∘L (Q.t ^ 2) ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g)) +
      (aeval Q.S pt ∘L Q.mg.Jg g - Q.mg.Jg g ∘L aeval Q.t pt) ∘L
        ((Q.t ^ 2) ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g)) := by
    rw [hap]
    ext1 x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [heq]
  have hJ : ‖ContinuousLinearMap.adjoint (Q.mg.Jg g)‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact Q.mg.opNorm_Jg_le (by simp; omega)
  calc _ ≤ ‖aeval Q.S pt * (Rq - Q.mg.Jg g ∘L (Q.t ^ 2) ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g))‖ +
        ‖(aeval Q.S pt ∘L Q.mg.Jg g - Q.mg.Jg g ∘L aeval Q.t pt) ∘L
          ((Q.t ^ 2) ∘L ContinuousLinearMap.adjoint (Q.mg.Jg g))‖ := norm_add_le _ _
    _ ≤ (B + 1) * θ * w + η * θ * (B * 1) := by
        refine add_le_add ((norm_mul_le _ _).trans (mul_le_mul hptS hRq (norm_nonneg _)
          (by positivity))) ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        refine mul_le_mul (hint.trans (mul_le_mul_of_nonneg_left hl1 hη0)) ?_ (norm_nonneg _)
          (by positivity)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ht2 hJ (norm_nonneg _) hB0)
    _ = θ * ((B + 1) * w + η * B) := by ring

set_option maxHeartbeats 400000 in
/-- **Proposition 4.6 (d)** from the facts it uses (BCNR Step 4): `‖S − D‖ ≤ η` and (4.9), (4.10)
(contained in `LowPowersConcl`) and `‖S^P − λZ‖ ≤ 2` (part (c)). -/
theorem split_of_facts {τ η B θ : ℝ} (hτ0 : 0 ≤ τ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hB1 : 1 + τ ≤ B)
    (hBt : ∀ k < Q.d, ‖Q.t ^ k‖ ≤ B) (hLP : MGData.LowPowersConcl Q.mg.grid τ η)
    (hlong : ‖Q.S ^ Q.P - (Q.lam : ℂ) • Q.Z‖ ≤ 2) (hθ : 0 ≤ θ) {pp pm : ℂ[X]}
    (hpp : X ^ 2 ∣ pp ∧ pp.natDegree < Q.d ∧ l1 pp ≤ θ ∧ ‖aeval Q.t pp‖ ≤ 1)
    (hpm : X ^ 2 ∣ pm ∧ pm.natDegree < Q.d ∧ l1 pm ≤ θ ∧ ‖aeval Q.t pm‖ ≤ 1) :
    ∃ g : ℂ[X], X ^ 2 ∣ g ∧ g.natDegree < 3 * Q.d * Q.P ∧ l1 g ≤ 2 * θ / Q.lam ∧
      ‖aeval Q.S g‖ ≤ 1 ∧
      ‖aeval Q.S g - (Q.Jp ∘L aeval Q.t pp ∘L ContinuousLinearMap.adjoint Q.Jp +
        Q.Jm ∘L aeval Q.t pm ∘L ContinuousLinearMap.adjoint Q.Jm)‖ ≤
        4 * θ * ((B + 1) * Q.varpi B η + η * B) := by
  have hd := Q.isBlock.1
  have hlam := Q.two_le_lam
  have hlam0 : 0 < Q.lam := by linarith
  have hB : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have htd : Q.t ^ Q.d = 0 := Q.isBlock.2.2.1
  have ht : ‖Q.t‖ ≤ B := norm_le_of_block hd htd hB0 hBt
  have ht2 : ‖Q.t ^ 2‖ ≤ B := norm_sq_le_of_block htd hB0 hBt
  -- the facts of the proof of (d)
  set R : Q.E →L[ℂ] Q.E := ((Q.lam : ℂ)⁻¹) • Q.S ^ Q.P with hR
  have hlamC : (Q.lam : ℂ) ≠ 0 := by exact_mod_cast hlam0.ne'
  have hRZ : ‖R - Q.Z‖ ≤ 2 / Q.lam := by
    have : R - Q.Z = ((Q.lam : ℂ)⁻¹) • (Q.S ^ Q.P - (Q.lam : ℂ) • Q.Z) := by
      rw [hR, smul_sub, smul_smul, inv_mul_cancel₀ hlamC, one_smul]
    rw [this, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hlong (by positivity)
  have hZ : ‖Q.Z‖ ≤ B := Q.norm_Z_le ht
  have hX1 : (X : ℂ[X]).natDegree ≤ Q.d := natDegree_X_le.trans hd
  have hl1X : l1 (X : ℂ[X]) = 1 := by simpa using Grid.l1_X_pow 1
  have hS : ‖Q.S‖ ≤ B + 1 := by
    have h := (hLP.2 X (by simpa using hX1)).2.1
    simp only [aeval_X, hl1X, mul_one] at h
    refine h.trans ?_
    have : max ‖Q.mg.grid.t‖ (1 + τ) ≤ B := max_le (by simpa using ht) hB1
    linarith
  have hSD : ‖Q.S - Q.D‖ ≤ η := hLP.1
  have h2l : 2 / Q.lam ≤ 1 := by rw [div_le_one hlam0]; exact hlam
  have hR2 : ‖R * R - (Q.Dp + Q.Dm)‖ ≤ (4 * B + 2) / Q.lam := by
    rw [← Q.Z_mul_Z]
    have heq : R * R - Q.Z * Q.Z = (R - Q.Z) * Q.Z + Q.Z * (R - Q.Z) + (R - Q.Z) * (R - Q.Z) := by
      simp only [sub_mul, mul_sub]; abel
    rw [heq]
    have h1 : ‖(R - Q.Z) * Q.Z‖ ≤ 2 / Q.lam * B :=
      (norm_mul_le _ _).trans (mul_le_mul hRZ hZ (norm_nonneg _) (by positivity))
    have h2 : ‖Q.Z * (R - Q.Z)‖ ≤ B * (2 / Q.lam) :=
      (norm_mul_le _ _).trans (mul_le_mul hZ hRZ (norm_nonneg _) hB0)
    have h3 : ‖(R - Q.Z) * (R - Q.Z)‖ ≤ 2 / Q.lam * (2 / Q.lam) :=
      (norm_mul_le _ _).trans (mul_le_mul hRZ hRZ (norm_nonneg _) (by positivity))
    have h4 : 2 / Q.lam * (2 / Q.lam) ≤ 2 / Q.lam := by
      have : 0 ≤ 2 / Q.lam := by positivity
      nlinarith
    calc _ ≤ ‖(R - Q.Z) * Q.Z + Q.Z * (R - Q.Z)‖ + ‖(R - Q.Z) * (R - Q.Z)‖ := norm_add_le _ _
      _ ≤ ‖(R - Q.Z) * Q.Z‖ + ‖Q.Z * (R - Q.Z)‖ + ‖(R - Q.Z) * (R - Q.Z)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 2 / Q.lam * B + B * (2 / Q.lam) + 2 / Q.lam := by linarith
      _ = (4 * B + 2) / Q.lam := by field_simp; try ring
  have hSR : ‖Q.S * R - (Q.Dp - Q.Dm)‖ ≤ (2 * B + 2) / Q.lam + η * B := by
    rw [← Q.D_mul_Z]
    have heq : Q.S * R - Q.D * Q.Z = Q.S * (R - Q.Z) + (Q.S - Q.D) * Q.Z := by
      simp only [sub_mul, mul_sub]; abel
    rw [heq]
    calc _ ≤ ‖Q.S * (R - Q.Z)‖ + ‖(Q.S - Q.D) * Q.Z‖ := norm_add_le _ _
      _ ≤ (B + 1) * (2 / Q.lam) + η * B :=
          add_le_add ((norm_mul_le _ _).trans (mul_le_mul hS hRZ (norm_nonneg _) (by positivity)))
            ((norm_mul_le _ _).trans (mul_le_mul hSD hZ (norm_nonneg _) hη0))
      _ = (2 * B + 2) / Q.lam + η * B := by field_simp; try ring
  -- `R_± = ½(R² ± SR)` and `‖R_± − D_±‖ ≤ ϖ`
  set Rp : Q.E →L[ℂ] Q.E := ((1 / 2 : ℂ)) • (R * R + Q.S * R) with hRp
  set Rm : Q.E →L[ℂ] Q.E := ((1 / 2 : ℂ)) • (R * R - Q.S * R) with hRm
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hRpD : ‖Rp - Q.Dp‖ ≤ Q.varpi B η := by
    have : Rp - Q.Dp = ((1 / 2 : ℂ)) • ((R * R - (Q.Dp + Q.Dm)) + (Q.S * R - (Q.Dp - Q.Dm))) := by
      rw [hRp]; module
    rw [this, norm_smul, hhalf, varpi]
    have := (norm_add_le _ _).trans (add_le_add hR2 hSR)
    calc _ ≤ 1 / 2 * ((4 * B + 2) / Q.lam + ((2 * B + 2) / Q.lam + η * B)) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by field_simp; try ring
  have hRmD : ‖Rm - Q.Dm‖ ≤ Q.varpi B η := by
    have : Rm - Q.Dm = ((1 / 2 : ℂ)) • ((R * R - (Q.Dp + Q.Dm)) - (Q.S * R - (Q.Dp - Q.Dm))) := by
      rw [hRm]; module
    rw [this, norm_smul, hhalf, varpi]
    have := (norm_sub_le _ _).trans (add_le_add hR2 hSR)
    calc _ ≤ 1 / 2 * ((4 * B + 2) / Q.lam + ((2 * B + 2) / Q.lam + η * B)) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by field_simp; try ring
  -- `R_± = r_±(S)` (the paper: `½(L² ± SL) = g_±(S)`)
  have hP1 : 1 ≤ Q.P := by have := Q.P_ge; omega
  set a1 : ℂ := ((Q.lam : ℂ)⁻¹) with ha1def
  set a2 : ℂ := a1 ^ 2 with ha2def
  set rp : ℂ[X] := C (1 / 2 : ℂ) * (C a2 * X ^ (2 * Q.P) + C a1 * X ^ (Q.P + 1)) with hrp
  set rm : ℂ[X] := C (1 / 2 : ℂ) * (C a2 * X ^ (2 * Q.P) - C a1 * X ^ (Q.P + 1)) with hrm
  have hRR : R * R = a2 • Q.S ^ (2 * Q.P) := by
    rw [hR, smul_mul_smul_comm, ← pow_add, show Q.P + Q.P = 2 * Q.P by ring, ha2def, sq]
  have hSRe : Q.S * R = a1 • Q.S ^ (Q.P + 1) := by
    rw [hR, mul_smul_comm, ← pow_succ']
  have haevp : aeval Q.S rp = Rp := by
    rw [hrp, hRp, hRR, hSRe, map_mul, aeval_C, map_add, aeval_C_mul_X_pow, aeval_C_mul_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_one_mul]
  have haevm : aeval Q.S rm = Rm := by
    rw [hrm, hRm, hRR, hSRe, map_mul, aeval_C, map_sub, aeval_C_mul_X_pow, aeval_C_mul_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_one_mul]
  have hX2 : (X : ℂ[X]) ^ 2 ∣ C a2 * X ^ (2 * Q.P) :=
    dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  have hX2' : (X : ℂ[X]) ^ 2 ∣ C a1 * X ^ (Q.P + 1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  have hdvdp : (X : ℂ[X]) ^ 2 ∣ rp := dvd_mul_of_dvd_right (dvd_add hX2 hX2') _
  have hdvdm : (X : ℂ[X]) ^ 2 ∣ rm := dvd_mul_of_dvd_right (dvd_sub hX2 hX2') _
  have ha1 : ‖a1‖ = 1 / Q.lam := by
    rw [ha1def, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0, one_div]
  have ha2 : ‖a2‖ ≤ ‖a1‖ := by
    rw [ha2def, norm_pow]
    refine pow_le_of_le_one (norm_nonneg _) ?_ two_ne_zero
    rw [ha1, div_le_one hlam0]; linarith
  have hl1r : ∀ r : ℂ[X], r = rp ∨ r = rm → l1 r ≤ 1 / Q.lam := by
    rintro r (rfl | rfl)
    · rw [hrp, l1_C_mul, hhalf]
      have := (l1_add_le _ _).trans (add_le_add (l1_C_mul_X_pow a2 (2 * Q.P)).le
        (l1_C_mul_X_pow a1 (Q.P + 1)).le)
      calc _ ≤ 1 / 2 * (‖a2‖ + ‖a1‖) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ ≤ 1 / Q.lam := by rw [← ha1]; linarith
    · rw [hrm, l1_C_mul, hhalf]
      have := (l1_sub_le _ _).trans (add_le_add (l1_C_mul_X_pow a2 (2 * Q.P)).le
        (l1_C_mul_X_pow a1 (Q.P + 1)).le)
      calc _ ≤ 1 / 2 * (‖a2‖ + ‖a1‖) := mul_le_mul_of_nonneg_left this (by norm_num)
        _ ≤ 1 / Q.lam := by rw [← ha1]; linarith
  obtain ⟨ppt, hppt, hl1p, hGp⟩ :=
    Q.copy_est hη0 hη1 hB1 hBt hLP hθ (g := 1) (by norm_num) hpp hRpD
  obtain ⟨pmt, hpmt, hl1m, hGm⟩ :=
    Q.copy_est hη0 hη1 hB1 hBt hLP hθ (g := 0) (by norm_num) hpm hRmD
  -- `G_0` and `A_0`
  obtain ⟨Gp, hGpdef⟩ : ∃ G : Q.E →L[ℂ] Q.E, G = aeval Q.S ppt * Rp := ⟨_, rfl⟩
  obtain ⟨Gm, hGmdef⟩ : ∃ G : Q.E →L[ℂ] Q.E, G = aeval Q.S pmt * Rm := ⟨_, rfl⟩
  obtain ⟨Ap, hApdef⟩ : ∃ A : Q.E →L[ℂ] Q.E,
      A = Q.mg.Jg 1 ∘L aeval Q.t pp ∘L ContinuousLinearMap.adjoint (Q.mg.Jg 1) := ⟨_, rfl⟩
  obtain ⟨Am, hAmdef⟩ : ∃ A : Q.E →L[ℂ] Q.E,
      A = Q.mg.Jg 0 ∘L aeval Q.t pm ∘L ContinuousLinearMap.adjoint (Q.mg.Jg 0) := ⟨_, rfl⟩
  rw [← hGpdef, ← hApdef] at hGp
  rw [← hGmdef, ← hAmdef] at hGm
  obtain ⟨G0, hG0⟩ : ∃ G : Q.E →L[ℂ] Q.E, G = Gp + Gm := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A : Q.E →L[ℂ] Q.E, A = Ap + Am := ⟨_, rfl⟩
  have hGA : ‖G0 - A0‖ ≤ 2 * (θ * ((B + 1) * Q.varpi B η + η * B)) := by
    have : G0 - A0 = (Gp - Ap) + (Gm - Am) := by rw [hG0, hA0]; abel
    rw [this, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hGp hGm)
  have hA0n : ‖A0‖ ≤ 1 := by
    rw [hA0, hApdef, hAmdef]
    exact Q.norm_two_copies_le _ _ zero_le_one hpp.2.2.2 hpm.2.2.2
  -- the polynomial `g_0`
  set g0 : ℂ[X] := ppt * rp + pmt * rm with hg0
  have hg0S : aeval Q.S g0 = G0 := by
    rw [hg0, map_add, map_mul (aeval Q.S) ppt rp, map_mul (aeval Q.S) pmt rm, haevp, haevm, hG0,
      hGpdef, hGmdef]
  have hg0d : (X : ℂ[X]) ^ 2 ∣ g0 :=
    dvd_add (dvd_mul_of_dvd_right hdvdp _) (dvd_mul_of_dvd_right hdvdm _)
  have hg0l : l1 g0 ≤ 2 * θ / Q.lam := by
    have h1 := (l1_mul_le ppt rp).trans (mul_le_mul hl1p (hl1r rp (Or.inl rfl)) (Grid.l1_nonneg _) hθ)
    have h2 := (l1_mul_le pmt rm).trans (mul_le_mul hl1m (hl1r rm (Or.inr rfl)) (Grid.l1_nonneg _) hθ)
    calc l1 g0 ≤ θ * (1 / Q.lam) + θ * (1 / Q.lam) := (l1_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 * θ / Q.lam := by ring
  -- reduction modulo `z^{3dP}` and normalization
  set N := 3 * Q.d * Q.P with hN
  have hSN : Q.S ^ N = 0 := by
    have := (Q.mg.grid.isBlock_S).2.2.1
    simpa [hN, mul_assoc] using this
  have hN0 : 0 < N := by positivity
  set g1 := ptrunc N g0
  have hg1S : aeval Q.S g1 = G0 := by rw [aeval_ptrunc hSN, hg0S]
  set m : ℝ := max 1 ‖G0‖ with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm0 : 0 < m := by linarith
  refine ⟨C ((m : ℂ)⁻¹) * g1, dvd_mul_of_dvd_right (X_pow_dvd_ptrunc hg0d) _,
    (natDegree_C_mul_le _ _).trans_lt (natDegree_ptrunc_lt hN0 _), ?_, ?_, ?_⟩
  · rw [l1_C_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    have h := (l1_ptrunc_le N g0).trans hg0l
    have hinv : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
    have := Grid.l1_nonneg g1
    calc m⁻¹ * l1 g1 ≤ 1 * l1 g1 := mul_le_mul_of_nonneg_right hinv this
      _ ≤ _ := by rw [one_mul]; exact h
  · rw [map_mul, aeval_C, hg1S, Algebra.algebraMap_eq_smul_one, smul_one_mul, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, inv_mul_le_iff₀ hm0, mul_one]
    exact le_max_right _ _
  · rw [map_mul, aeval_C, hg1S, Algebra.algebraMap_eq_smul_one, smul_one_mul]
    have hA0' : Q.Jp ∘L aeval Q.t pp ∘L ContinuousLinearMap.adjoint Q.Jp +
        Q.Jm ∘L aeval Q.t pm ∘L ContinuousLinearMap.adjoint Q.Jm = A0 := by
      rw [hA0, hApdef, hAmdef]
    rw [hA0']
    have hcl : ‖((m : ℂ)⁻¹) • G0 - G0‖ ≤ ‖G0 - A0‖ := by
      have heq : ((m : ℂ)⁻¹) • G0 - G0 = (((m⁻¹ - 1 : ℝ)) : ℂ) • G0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]; module
      rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [inv_le_one_of_one_le₀ hm1])]
      have hGle : ‖G0‖ ≤ ‖G0 - A0‖ + 1 := by
        calc ‖G0‖ = ‖(G0 - A0) + A0‖ := by rw [sub_add_cancel]
          _ ≤ ‖G0 - A0‖ + ‖A0‖ := norm_add_le _ _
          _ ≤ _ := add_le_add le_rfl hA0n
      by_cases h1 : ‖G0‖ ≤ 1
      · rw [show m = 1 from max_eq_left h1]; simp
      · have hmG : m = ‖G0‖ := max_eq_right (by linarith)
        rw [hmG]
        have hG0 : 0 < ‖G0‖ := by linarith
        rw [neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hG0.ne']
        linarith
    calc ‖((m : ℂ)⁻¹) • G0 - A0‖ = ‖(((m : ℂ)⁻¹) • G0 - G0) + (G0 - A0)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖((m : ℂ)⁻¹) • G0 - G0‖ + ‖G0 - A0‖ := norm_add_le _ _
      _ ≤ ‖G0 - A0‖ + ‖G0 - A0‖ := add_le_add hcl le_rfl
      _ ≤ 4 * θ * ((B + 1) * Q.varpi B η + η * B) := by linarith

/-- **Proposition 4.6 (d)** (splitting): under (4.15), `M_0 ≤ u⁶ρ^{P_0−1}` and `P ≥ P_0`, for all
`p_± ∈ z²ℂ[z]` of degree `< d` with `|p_±|₁ ≤ θ`, `‖p_±(t)‖ ≤ 1` there is `g ∈ z²ℂ[z]` of degree
`< 3dP` with `|g|₁ ≤ 2θ/λ`, `‖g(S)‖ ≤ 1` and
`‖g(S) − J_+p_+(t)J_+^* − J_−p_−(t)J_−^*‖ ≤ 4θ[(B+1)ϖ + ηB]`. -/
theorem split {τ η B θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hρd : Q.ρ ^ Q.d ≤ 1 + τ) (hB1 : 1 + τ ≤ B) (hBt : ∀ k < Q.d, ‖Q.t ^ k‖ ≤ B)
    (hu : (6 * (Q.d : ℝ) - 1) * Q.mg.C1 τ * Q.u ≤ η / (2 * (Q.d + 1) * B ^ 2))
    (hC2 : 2 * Q.mg.C2 τ * Q.u ≤ 1)
    {P0 : ℕ} (hM0 : Q.mg.M0 ≤ Q.u ^ 6 * Q.ρ ^ (P0 - 1)) (hP : P0 ≤ Q.P)
    (hθ : 0 < θ) {pp pm : ℂ[X]}
    (hpp : X ^ 2 ∣ pp ∧ pp.natDegree < Q.d ∧ l1 pp ≤ θ ∧ ‖aeval Q.t pp‖ ≤ 1)
    (hpm : X ^ 2 ∣ pm ∧ pm.natDegree < Q.d ∧ l1 pm ≤ θ ∧ ‖aeval Q.t pm‖ ≤ 1) :
    ∃ g : ℂ[X], X ^ 2 ∣ g ∧ g.natDegree < 3 * Q.d * Q.P ∧ l1 g ≤ 2 * θ / Q.lam ∧
      ‖aeval Q.S g‖ ≤ 1 ∧
      ‖aeval Q.S g - (Q.Jp ∘L aeval Q.t pp ∘L ContinuousLinearMap.adjoint Q.Jp +
        Q.Jm ∘L aeval Q.t pm ∘L ContinuousLinearMap.adjoint Q.Jm)‖ ≤
        4 * θ * ((B + 1) * Q.varpi B η + η * B) :=
  Q.split_of_facts hτ0.le hη0.le hη1 hB1 hBt
    (Q.lowPowers hτ0 hτ1 hη1 hρd hB1 hBt hu hM0 hP) (Q.longPower hτ0.le hτ1 hρd hC2) hθ.le hpp hpm

end SepParams

end Gadget

end InvSubset
