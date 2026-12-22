/-
InvSubset/IH/Appendix/Scales.lean — the scales of a tower with (B1) and (B2).

Paper labels: `eq:bw-scales` (A.1), `lem:bw-coord` (Lemma A.3(c)), `lem:bw-hier` (Lemma A.5),
`eq:mg-u` (4.14), `eq:gadget` (4.13), `app:bcnr` (Appendix A), `def:tower` (Definition 3.3).

Paper (`app_bcnr.tex`), "Consequences of (B1) and (B2)":

  "At a separation level n, condition (4.14) with G = 2 reads (4d_n−1)C_1u_n ≤ η_{n+1}/(2(d_n+1)B_n²),
   C_2u_n ≤ 1, and M_0 ≤ u_n⁶ρ_n^{P^{(n)}−1}, where C_1 ≥ κ_n ≥ 1 (note that ξ_0(e_n) = 1 and ‖e_n‖ = 1),
   B_n ≥ 1, η_{n+1} ≤ 1, and M_0 ≥ 1. Hence
     (A.1)  ρ_n^{d_n} ≤ 2,  u_nκ_n ≤ 1/12,  u_n ≤ 1/12,  u_nκ_nB_n² ≤ 1/42 if d_n ≥ 2,  P^{(n)} > 21 d_n.
   For the last inequality, ρ_n^{P^{(n)}−1} ≥ u_n^{−6} ≥ 12⁶ > 2^{21} ≥ ρ_n^{21d_n}. Since d_1 = 2P^{(0)} ≥ 6,
   (H2) gives d_n ≥ 2 for n ≥ 1."

  Lemma A.3(c): "At a separation level, for d_n ≤ i < P^{(n)}, e^{(n+1)}_i = u_n²ρ_n^iφ_{0,i} and
   e^{(n+1)}_{N_n+i} = u_n⁵ρ_n^iφ_{d_n,i}."

  Lemma A.5: "Let n be a separation level and m > n. Then κ_m ≥ ½u_n^{−5}. Consequently, if m > n is a
   separation level, then u_m ≤ (1/6)u_n⁵ and u_mB_m² ≤ (1/21)u_n⁵. In particular u_n → 0 along the separation
   levels."

  Proof of Lemma A.5: "[…] ‖e^{(n+1)}_{N_n+d_n}‖ = u_n⁵ρ_n^{d_n} ≤ 2u_n⁵, and N_n+d_n < d_{n+1}. By Lemma A.3(a),
   e^{(m)}_i = U_{m−1}⋯U_{n+1}e^{(n+1)}_i for i < d_{n+1}, and the U_j are isometries. So
   ‖e^{(m)}_{N_n+d_n}‖ ≤ 2u_n⁵, and the coordinate functional of this basis vector has norm at least
   ½u_n^{−5}; hence κ_m ≥ ½u_n^{−5}. Now (A.1) at the level m, where d_m ≥ 2, gives
   u_m ≤ (12κ_m)^{−1} ≤ (1/6)u_n⁵ and u_mB_m² ≤ (42κ_m)^{−1} ≤ (1/21)u_n⁵. In particular u_m ≤ (1/6)u_n, so
   u_n → 0 along the separation levels."

Lean:
* (A.1) is `SepLevel.{rho_pow_le, u_mul_κ_le, u_le, u_mul_κ_mul_B_sq_le, lt_P}`; "`d_n ≥ 2` for `n ≥ 1`" is
  `BCNRData.two_le_d`.
* Lemma A.3(c) is `SepLevel.pow_e_gap_zero` and `SepLevel.pow_e_gap_one`, with `T_{n+1}^i e_{n+1}` for `e^{(n+1)}_i`.
* The composite `U_{m−1}⋯U_{n+1}` is `BCNRData.comp` with `ω = true` at every level (`comp_true_vec`).
* Lemma A.5: `κ_m ≥ ½u_n^{−5}` is `BCNRData.one_le_κ_mul`, in the form `1 ≤ 2u_n⁵κ_m` and for a separation level `m`
  (where `SepLevel.κ` is defined); the consequences are `u_le_of_lt` and `tendsto_uSeq` (along `n ≡ 0 (mod 3)`).
-/
import InvSubset.IH.Appendix.Basic

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### The coordinate vectors of a grid -/

section Coord

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R P : ℕ}
  (φ : OrthonormalBasis (Fin R × Fin P) ℂ E)

lemma inner_coordVec {r i r' i' : ℕ} (hr : r < R) (hi : i < P) :
    ⟪coordVec φ r i, coordVec φ r' i'⟫_ℂ = if r = r' ∧ i = i' then 1 else 0 := by
  rw [coordVec, dite_eq_left ⟨hr, hi⟩, coordVec]
  by_cases h : r' < R ∧ i' < P
  · rw [dite_eq_left h, orthonormal_iff_ite.1 φ.orthonormal]
    simp [Prod.ext_iff, Fin.ext_iff]
  · rw [dite_eq_right h, inner_zero_right, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h ⟨hr, hi⟩

lemma norm_coordVec {r i : ℕ} (hr : r < R) (hi : i < P) : ‖coordVec φ r i‖ = 1 := by
  rw [coordVec, dite_eq_left ⟨hr, hi⟩]; exact φ.orthonormal.1 _

end Coord

/-! ### (A.1) -/

namespace SepLevel

section Tower

variable {𝔗 : HTower} {n : ℕ}

lemma rho_pow_eq : ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ^ 𝔗.d n = 1 + 𝔗.τ n :=
  Real.rpow_inv_natCast_pow (by linarith [𝔗.τ_pos n]) (by have := 𝔗.one_le_d n; omega)

/-- **(A.1)**: `ρ_n^{d_n} ≤ 2`. -/
theorem rho_pow_le : ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ^ 𝔗.d n ≤ 2 := by
  rw [rho_pow_eq]; linarith [𝔗.τ_le_one n]

lemma one_lt_rho : 1 < (1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹) :=
  Real.one_lt_rpow (by linarith [𝔗.τ_pos n])
    (inv_pos.2 (by exact_mod_cast 𝔗.one_le_d n))

end Tower

variable {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n)

lemma κ_nonneg : 0 ≤ L.κ := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- "`κ_n ≥ 1` (note that `ξ_0(e_n) = 1` and `‖e_n‖ = 1`)" -/
lemma one_le_κ : 1 ≤ L.κ := by
  have h := L.ξ_apply ⟨0, 𝔗.one_le_d n⟩ ⟨0, 𝔗.one_le_d n⟩
  simp only [pow_zero, ite_true] at h
  have h1 := (L.ξ ⟨0, 𝔗.one_le_d n⟩).le_opNorm (𝔗.e n)
  rw [𝔗.e_norm, mul_one] at h1
  have h2 : (1 : ℝ) = ‖L.ξ ⟨0, 𝔗.one_le_d n⟩ (𝔗.e n)‖ := by
    rw [show L.ξ ⟨0, 𝔗.one_le_d n⟩ (𝔗.e n) = 1 from h, norm_one]
  rw [h2]
  exact h1.trans (Finset.single_le_sum (f := fun i => ‖L.ξ i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _))

lemma one_le_B : 1 ≤ L.B := by linarith [L.B_ge, 𝔗.τ_pos n]

/-- `(4d_n − 1)κ_nu_nB_n²·2(d_n+1) ≤ 1` -/
lemma small' : (4 * (𝔗.d n : ℝ) - 1) * (L.u * L.κ * L.B ^ 2) * (2 * ((𝔗.d n : ℝ) + 1)) ≤ 1 := by
  have hd : (1 : ℝ) ≤ 𝔗.d n := by exact_mod_cast 𝔗.one_le_d n
  have hB := L.one_le_B
  have hη : 𝔗.η (n + 1) ≤ 1 := (𝔗.η_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have h := L.small
  rw [le_div_iff₀ (by positivity)] at h
  calc _ = (4 * (𝔗.d n : ℝ) - 1) * (∑ i, ‖L.ξ i‖) * L.u * (2 * ((𝔗.d n : ℝ) + 1) * L.B ^ 2) := by
        rw [κ]; ring
    _ ≤ 1 := h.trans hη

/-- **(A.1)**: `u_nκ_n ≤ 1/12`. -/
theorem u_mul_κ_le : L.u * L.κ ≤ 1 / 12 := by
  have hd : (1 : ℝ) ≤ 𝔗.d n := by exact_mod_cast 𝔗.one_le_d n
  have h0 : 0 ≤ L.u * L.κ := mul_nonneg L.u_pos.le L.κ_nonneg
  have hB : 1 ≤ L.B ^ 2 := one_le_pow₀ L.one_le_B
  have h1 : L.u * L.κ ≤ L.u * L.κ * L.B ^ 2 := le_mul_of_one_le_right h0 hB
  have h2 : 12 ≤ (4 * (𝔗.d n : ℝ) - 1) * (2 * ((𝔗.d n : ℝ) + 1)) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (h0.trans h1)
  linarith [L.small']

/-- **(A.1)**: `u_n ≤ 1/12`. -/
theorem u_le : L.u ≤ 1 / 12 :=
  (le_mul_of_one_le_right L.u_pos.le L.one_le_κ).trans L.u_mul_κ_le

/-- **(A.1)**: `u_nκ_nB_n² ≤ 1/42` if `d_n ≥ 2`. -/
theorem u_mul_κ_mul_B_sq_le (hd : 2 ≤ 𝔗.d n) : L.u * L.κ * L.B ^ 2 ≤ 1 / 42 := by
  have hd : (2 : ℝ) ≤ 𝔗.d n := by exact_mod_cast hd
  have h0 : 0 ≤ L.u * L.κ * L.B ^ 2 := mul_nonneg (mul_nonneg L.u_pos.le L.κ_nonneg) (sq_nonneg _)
  have h2 : 42 ≤ (4 * (𝔗.d n : ℝ) - 1) * (2 * ((𝔗.d n : ℝ) + 1)) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  linarith [L.small']

/-- **(A.1)**: `P^{(n)} > 21d_n`, from `ρ_n^{P^{(n)}−1} ≥ u_n^{−6} ≥ 12⁶ > 2^{21} ≥ ρ_n^{21d_n}`. -/
theorem lt_P : 21 * 𝔗.d n < L.P := by
  by_contra hP
  have hρ := one_lt_rho (𝔗 := 𝔗) (n := n)
  set ρ := (1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹) with hρdef
  have h1 : ρ ^ (L.P - 1) ≤ 2 ^ 21 := by
    calc ρ ^ (L.P - 1) ≤ ρ ^ (𝔗.d n * 21) := pow_le_pow_right₀ hρ.le (by omega)
      _ = (ρ ^ 𝔗.d n) ^ 21 := pow_mul _ _ _
      _ ≤ 2 ^ 21 := pow_le_pow_left₀ (by positivity) rho_pow_le _
  have h2 : L.u ^ 6 ≤ (1 / 12) ^ 6 := pow_le_pow_left₀ L.u_pos.le L.u_le _
  have h3 : L.u ^ 6 * ρ ^ (L.P - 1) ≤ (1 / 12) ^ 6 * 2 ^ 21 :=
    mul_le_mul h2 h1 (by positivity) (by positivity)
  have h4 := L.long
  rw [← hρdef] at h4
  norm_num at h3
  linarith

lemma d_le_N : 𝔗.d n ≤ L.N := by
  have := L.P_ge
  exact Nat.le_mul_of_pos_right _ (by omega)

lemma one_le_N : 1 ≤ L.N := (𝔗.one_le_d n).trans L.d_le_N

/-! ### Lemma A.3(c) -/

/-- **Lemma A.3(c)**, the row `0`: `e^{(n+1)}_i = u_n²ρ_n^iφ_{0,i}` for `d_n ≤ i < P^{(n)}`. -/
lemma pow_e_gap_zero {i : ℕ} (h1 : 𝔗.d n ≤ i) (h2 : i < L.P) :
    (𝔗.T (n + 1) ^ i) (𝔗.e (n + 1)) =
      ((L.u ^ 2 * ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ^ i : ℝ) : ℂ) • coordVec L.grid.φ 0 i := by
  have h := L.grid.gap 0 0 i (𝔗.one_le_d n) (by omega) h2
  simpa [chainVec] using h

/-- **Lemma A.3(c)**, the row `d_n`: `e^{(n+1)}_{N_n+i} = u_n⁵ρ_n^iφ_{d_n,i}` for `d_n ≤ i < P^{(n)}`. -/
lemma pow_e_gap_one {i : ℕ} (h1 : 𝔗.d n ≤ i) (h2 : i < L.P) :
    (𝔗.T (n + 1) ^ (L.N + i)) (𝔗.e (n + 1)) =
      ((L.u ^ 5 * ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ^ i : ℝ) : ℂ) • coordVec L.grid.φ (𝔗.d n) i := by
  have h := L.grid.gap 1 0 i (𝔗.one_le_d n) (by omega) h2
  simpa [chainVec, N] using h

/-- `‖e^{(n+1)}_{N_n+d_n}‖ = u_n⁵ρ_n^{d_n} ≤ 2u_n⁵` -/
lemma norm_vec_N_add_d_le : ‖𝔗.vec (n + 1) (X ^ (L.N + 𝔗.d n))‖ ≤ 2 * L.u ^ 5 := by
  have hP := L.P_ge
  have hd := 𝔗.one_le_d n
  have hρ := one_lt_rho (𝔗 := 𝔗) (n := n)
  have hu := L.u_pos
  rw [HTower.vec_X_pow, L.pow_e_gap_one le_rfl (by omega), norm_smul,
    norm_coordVec _ (by omega) (by omega), mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_comm]
  exact mul_le_mul_of_nonneg_right rho_pow_le (by positivity)

end SepLevel

/-! ### Lemma A.5 -/

namespace BCNRData

variable {𝔗 : HTower} (𝔅 : BCNRData 𝔗)

include 𝔅 in
/-- "Since `d_1 = 2P^{(0)} ≥ 6`, (H2) gives `d_n ≥ 2` for `n ≥ 1`." -/
theorem two_le_d {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 𝔗.d n := by
  have h := (𝔅.sep 0 (by norm_num)).d_succ
  have h1 := (𝔅.sep 0 (by norm_num)).one_le_N
  have h2 := 𝔗.d_le_of_le hn
  rw [zero_add] at h
  omega

/-- `e^{(m)}_i = U_{m−1}⋯U_{m₀}e^{(m₀)}_i`, for polynomials: `U_{m−1}⋯U_{m₀}` keeps the coordinates. -/
lemma comp_true_vec {m₀ m : ℕ} (h : m₀ ≤ m) {q : ℂ[X]} (hq : q.natDegree < 𝔗.d m₀) :
    𝔅.comp (fun _ => true) h (𝔗.vec m₀ q) = 𝔗.vec m q := by
  induction m, h using Nat.le_induction with
  | base => rw [comp_self]
  | succ k hk ih =>
    rw [comp_succ _ _ hk, ih, ite_eq_left rfl, 𝔅.U_vec k (hq.trans_le (𝔗.d_le_of_le hk))]

include 𝔅 in
/-- **Lemma A.5**, first assertion: `κ_m ≥ ½u_n^{−5}` for `m > n`. -/
theorem one_le_κ_mul {n m : ℕ} (L : SepLevel 𝔗 n) (L' : SepLevel 𝔗 m) (h : n < m) :
    1 ≤ 2 * L.u ^ 5 * L'.κ := by
  have hdN : L.N + 𝔗.d n < 𝔗.d (n + 1) := by
    have h1 : 2 * 𝔗.d n ≤ L.N := by
      rw [SepLevel.N, mul_comm]; exact Nat.mul_le_mul_left _ (by have := L.P_ge; omega)
    have := 𝔗.one_le_d n
    rw [L.d_succ]; omega
  have hm : L.N + 𝔗.d n < 𝔗.d m := hdN.trans_le (𝔗.d_le_of_le h)
  have hnorm : ‖𝔗.vec m (X ^ (L.N + 𝔗.d n))‖ ≤ 2 * L.u ^ 5 := by
    rw [← 𝔅.comp_true_vec h (by rwa [natDegree_X_pow]), LinearIsometry.norm_map]
    exact L.norm_vec_N_add_d_le
  have hξ := L'.ξ_apply ⟨_, hm⟩ ⟨_, hm⟩
  rw [ite_eq_left rfl, ← HTower.vec_X_pow] at hξ
  have h1 := (L'.ξ ⟨_, hm⟩).le_opNorm (𝔗.vec m (X ^ (L.N + 𝔗.d n)))
  rw [hξ, norm_one] at h1
  have h2 : ‖L'.ξ ⟨_, hm⟩‖ ≤ L'.κ :=
    Finset.single_le_sum (f := fun i => ‖L'.ξ i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  calc (1 : ℝ) ≤ _ := h1
    _ ≤ L'.κ * (2 * L.u ^ 5) := mul_le_mul h2 hnorm (norm_nonneg _) L'.κ_nonneg
    _ = _ := mul_comm _ _

/-- **Lemma A.5**: `u_m ≤ (1/6)u_n⁵` and `u_mB_m² ≤ (1/21)u_n⁵` for separation levels `n < m`. -/
theorem u_le_of_lt {n m : ℕ} (hn : n % 3 ≠ 2) (hm : m % 3 ≠ 2) (h : n < m) :
    (𝔅.sep m hm).u ≤ (𝔅.sep n hn).u ^ 5 / 6 ∧
      (𝔅.sep m hm).u * (𝔅.sep m hm).B ^ 2 ≤ (𝔅.sep n hn).u ^ 5 / 21 := by
  set L := 𝔅.sep n hn
  set L' := 𝔅.sep m hm
  have hκ := 𝔅.one_le_κ_mul L L' h
  have h5 : 0 ≤ 2 * L.u ^ 5 := by have := L.u_pos; positivity
  have key : ∀ {x c : ℝ}, 0 ≤ x → x * L'.κ ≤ c → x ≤ 2 * L.u ^ 5 * c := fun {x c} hx hc =>
    calc x ≤ x * (2 * L.u ^ 5 * L'.κ) := le_mul_of_one_le_right hx hκ
      _ = 2 * L.u ^ 5 * (x * L'.κ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc h5
  have hB := L'.u_mul_κ_mul_B_sq_le (𝔅.two_le_d (by omega))
  constructor
  · linarith [key L'.u_pos.le L'.u_mul_κ_le]
  · have := key (x := L'.u * L'.B ^ 2) (mul_nonneg L'.u_pos.le (sq_nonneg _))
      (c := 1 / 42) (by linarith)
    linarith

/-- **Lemma A.5**, last sentence: `u_n → 0`, along the levels `n ≡ 0 (mod 3)`. -/
theorem tendsto_uSeq : Tendsto (fun j => 𝔅.uSeq (3 * j)) atTop (𝓝 0) := by
  have hj : ∀ j, (3 * j) % 3 ≠ 2 := fun j => by omega
  have hpos : ∀ j, 0 ≤ 𝔅.uSeq (3 * j) := fun j => by rw [𝔅.uSeq_sep (hj j)]; exact (SepLevel.u_pos _).le
  have hstep : ∀ j, 𝔅.uSeq (3 * j) ≤ (1 / 6 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => rw [𝔅.uSeq_sep (hj 0), pow_zero]; exact (SepLevel.u_lt_one _).le
    | succ j ih =>
      have h := (𝔅.u_le_of_lt (hj j) (hj (j + 1)) (by omega)).1
      rw [← 𝔅.uSeq_sep, ← 𝔅.uSeq_sep] at h
      have h1 : 𝔅.uSeq (3 * j) ^ 5 ≤ 𝔅.uSeq (3 * j) :=
        pow_le_of_le_one (hpos j) (ih.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
      rw [pow_succ]
      linarith
  exact squeeze_zero hpos hstep (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end BCNRData

end InvSubset
