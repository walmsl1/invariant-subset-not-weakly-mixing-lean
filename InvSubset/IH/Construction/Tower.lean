/-
InvSubset/IH/Construction/Tower.lean — the construction gives a tower (Lemma 7.2).

Paper labels: `lem:tower` (Lemma 7.2), `def:tower` (Definition 3.3), `subsec:construction` (Section 7.1),
`eq:budget` (7.1), `thm:main` (Theorem 1.1).

Paper (`inverse_hyp.tex`):

  Lemma 7.2. "The blocks (K_n,T_n,e_n), the isometries V_n, the operators W_n^±, the numbers τ_n, η_{n+1}, θ_n,
   ν_{n+1}, and μ_{n+1}, the polynomials q_n, and the integers c_n of Section 7.1 form a tower in the sense of
   Definition 3.3."

  Proof, "The remaining conditions": "(H2): d_{n+1} = 3d_nP^{(n)} ≥ 3d_n at the separation levels and
   d_{n+1} ≥ d_n at the conversion levels; so the sequence (d_n) is nondecreasing and tends to infinity. (H4),
   second sentence: […] Thus ν_j ≤ 2^{−j−2}μ̄_{j−1} for all j ≥ 1. If n_0 ≡ 0 (mod 3) and j ≥ n_0+2, then
   μ̄_{j−1} ≤ μ_{n_0+1}. Therefore Σ_{j≥n_0+2} ν_j ≤ μ_{n_0+1} Σ_{j≥n_0+2} 2^{−j−2} = 2^{−n_0−3}μ_{n_0+1} ≤
   μ_{n_0+1}/4."

Lean: Lemma 7.2 is the pair `Params.tower : HTower`, for (H1)–(H5), and `Params.convData : ConvData α tower`, for
`q_n`, `c_n` and (H6). The conditions that relate two consecutive levels are the fields of `HStep`; here (H2) and
the second sentence of (H4) are added. `Params.etaTail_zero_le` is `η̃_0 = Σ_{j≥1} η_j ≤ τ_0`, which the proof of
Theorem 1.1 uses. Differences from the paper: `DEVIATIONS.md`, IH9.3, IH9.6.
-/
import InvSubset.IH.Construction.Next

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

namespace Params

variable (P : Params)

/-- The sequence `ν` (`ν_0` is a dummy value). -/
def nuSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => (P.stp n).ν

/-- The sequence `η` (`η_0` is a dummy value). -/
def etaSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => (P.stp n).η

/-- The sequence `μ` (`μ_0` is a dummy value). -/
def muSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => (P.stp n).μ

/-! ### (H2) -/

lemma d_mono : Monotone fun n => (P.lev n).d :=
  monotone_nat_of_le_succ fun n => (P.stp n).H2_mono

/-- `d_{3k} ≥ k + 1`. -/
lemma le_d_three_mul (k : ℕ) : k + 1 ≤ (P.lev (3 * k)).d := by
  induction k with
  | zero => exact (P.lev (3 * 0)).isBlock.1
  | succ k ih =>
    have h1 := (P.stp (3 * k)).H2_sep (by omega)
    have h2 : (P.lev (3 * k + 1)).d ≤ (P.lev (3 * (k + 1))).d :=
      P.d_mono (show 3 * k + 1 ≤ 3 * (k + 1) by omega)
    omega

/-- (H2): `d_n → ∞`. -/
lemma tendsto_d : Tendsto (fun n => (P.lev n).d) atTop atTop :=
  tendsto_atTop_atTop_of_monotone P.d_mono fun k =>
    ⟨3 * k, (Nat.le_succ k).trans (P.le_d_three_mul k)⟩

/-! ### (H4), second sentence -/

/-- `μ̄` is nonincreasing. -/
lemma μb_anti : Antitone fun n => (P.lev n).μb :=
  antitone_nat_of_succ_le fun n => (P.stp n).μb_le

/-- (H4), second sentence: `Σ_{j ≥ n₀+2} ν_j ≤ μ_{n₀+1}/4`. -/
lemma nu_tail (n₀ : ℕ) (hn₀ : n₀ % 3 = 0) (N : ℕ) :
    ∑ j ∈ Finset.Ico (n₀ + 2) N, P.nuSeq j ≤ P.muSeq (n₀ + 1) / 4 := by
  set M := P.muSeq (n₀ + 1) with hM
  have hM0 : 0 < M := (P.stp n₀).μ_pos
  -- `ν_{n₀+2+k} ≤ 2^{−k} · M/16`
  have hν : ∀ k, P.nuSeq (n₀ + 2 + k) ≤ (1 / 2 : ℝ) ^ k * (M / 16) := by
    intro k
    have h1 : P.nuSeq (n₀ + 2 + k) = (P.stp (n₀ + 1 + k)).ν := by
      rw [show n₀ + 2 + k = (n₀ + 1 + k) + 1 by ring]; rfl
    have h2 := (P.stp (n₀ + 1 + k)).ν_le
    have h3 : (P.lev (n₀ + 1 + k)).μb ≤ M :=
      (P.μb_anti (show n₀ + 1 ≤ n₀ + 1 + k by omega)).trans ((P.stp n₀).μb_le_μ hn₀)
    have h4 : (1 / 2 : ℝ) ^ (n₀ + 1 + k + 3) ≤ (1 / 2 : ℝ) ^ (k + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [h1]
    calc _ ≤ (1 / 2 : ℝ) ^ (n₀ + 1 + k + 3) * (P.lev (n₀ + 1 + k)).μb := h2
      _ ≤ (1 / 2 : ℝ) ^ (k + 4) * M :=
          mul_le_mul h4 h3 (Level.μb_pos _).le (by positivity)
      _ = _ := by rw [pow_add]; ring
  rw [Finset.sum_Ico_eq_sum_range]
  calc _ ≤ ∑ k ∈ Finset.range (N - (n₀ + 2)), (1 / 2 : ℝ) ^ k * (M / 16) :=
        Finset.sum_le_sum fun k _ => hν k
    _ = (∑ k ∈ Finset.range (N - (n₀ + 2)), (1 / 2 : ℝ) ^ k) * (M / 16) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (M / 16) := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
    _ ≤ M / 4 := by linarith

/-! ### Lemma 7.2 -/

/-- **Lemma 7.2** (`lem:tower`), the data of Definition 3.3 with (H1)–(H5). -/
def tower : HTower where
  K := fun n => (P.lev n).K
  nacg := fun n => (P.lev n).nacg
  ips := fun n => (P.lev n).ips
  fd := fun n => (P.lev n).fd
  d := fun n => (P.lev n).d
  T := fun n => (P.lev n).T
  e := fun n => (P.lev n).e
  isBlock := fun n => (P.lev n).isBlock
  e_norm := fun n => (P.lev_good n).1
  d_zero := rfl
  T_zero := rfl
  V := fun n => (P.stp n).V
  Wp := fun n => (P.stp n).Wp
  Wm := fun n => (P.stp n).Wm
  τ := tauSeq P.τ₀
  η := P.etaSeq
  θ := fun n => (P.lev n).θ
  ν := P.nuSeq
  μ := P.muSeq
  τ_pos := tauSeq_pos P.τ₀_pos
  τ_le_one := tauSeq_le P.τ₀_pos P.τ₀_le_one
  τ_anti := tauSeq_anti P.τ₀_pos
  η_pos := fun n => (P.stp n).η_pos
  η_le := fun n => (P.stp n).η_le.trans
    (mul_le_of_le_one_left (by positivity) P.τ₀_le_one)
  θ_pos := fun n => (P.lev n).θ_pos
  θ_le_one := fun n => (P.lev n).θ_le_one
  ν_pos := fun n => (P.stp n).ν_pos
  μ_pos := fun n _ => (P.stp n).μ_pos
  H1_fwd := fun n => (P.stp n).H1_fwd
  H1_adj := fun n => (P.stp n).H1_adj
  H1_norm := fun n => (P.stp n).H1_norm
  H2_mono := fun n => (P.stp n).H2_mono
  H2_tendsto := P.tendsto_d
  H3_Wp := fun n => (P.stp n).H3_Wp
  H3_Wm := fun n => (P.stp n).H3_Wm
  H3_bessel := fun n => (P.stp n).H3_bessel
  H4 := fun n => (P.stp n).H4
  H4_tail := P.nu_tail
  H5 := fun n => (P.stp n).H5

/-- **Lemma 7.2** (`lem:tower`), the polynomials `q_n`, the integers `c_n` and (H6). -/
def convData : ConvData P.α P.tower where
  q := P.q
  c := fun n => (P.stp n).c
  deg_q := fun n hn => ((P.lev_good n).2 hn).1
  one_le_c := fun n => (P.stp n).one_le_c
  c_le := fun n => (P.stp n).c_le
  H6_fwd := fun n => (P.stp n).H6_fwd
  H6_adj := fun n => (P.stp n).H6_adj
  H6_norm := fun n => (P.stp n).H6_norm

/-- (S1), (C1): `η_{n+1} ≤ τ_0 2^{−n−1}`. -/
lemma η_le' (n : ℕ) : P.tower.η (n + 1) ≤ P.τ₀ * (1 / 2 : ℝ) ^ (n + 1) :=
  (P.stp n).η_le

/-- `η̃_0 = Σ_{j≥1} η_j ≤ τ_0`. -/
lemma etaTail_zero_le : P.tower.etaTail 0 ≤ P.τ₀ := by
  have hs : HasSum (fun j : ℕ => P.τ₀ * (1 / 2 : ℝ) ^ (j + 1)) P.τ₀ := by
    have := (hasSum_geometric_two).mul_left (P.τ₀ / 2)
    convert this using 1
    · ext j; rw [pow_succ]; ring
    · ring
  refine ((P.tower.summable_etaTail 0).tsum_le_tsum (fun j => ?_) hs.summable).trans_eq
    hs.tsum_eq
  rw [show 0 + 1 + j = j + 1 by ring]
  exact P.η_le' j

end Params

end InvSubset
