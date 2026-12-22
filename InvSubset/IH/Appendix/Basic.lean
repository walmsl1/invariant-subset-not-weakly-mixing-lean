/-
InvSubset/IH/Appendix/Basic.lean — shared definitions for Appendix A, with the few lemmas on them
that more than one file needs.

Paper labels: `app:bcnr` (Appendix A), "Setting and statement" (Section A.1), `lem:bw-coord` (Lemma A.3),
`lem:bw-skew` (Lemma A.4), `lem:bw-transport` (Lemma A.6), `thm:bw-witness` (Theorem A.1).

Paper (`app_bcnr.tex`), Section A.1, "Notation":

  "At a separation level n we write J_−^{(n)} and J_+^{(n)} for the isometries J_− and J_+ of the two copy
   heads, […] N_n = d_nP^{(n)}, so that d_{n+1} = 2N_n; g_n(z) = −λ_n^{-1}z^{P^{(n)}−1} + u_n^{-3}z^{N_n}.
   For every level n let κ_n be the constant κ of the block (K_n,T_n,e_n), B_n = max{1+τ_n, max_{k<d_n}‖T_n^k‖},
   and e^{(n)}_i = T_n^ie_n (i<d_n) the cyclic basis of K_n, that is, the chain of the block […]; and let U_n : K_n → K_{n+1} be J_−^{(n)} at a
   separation level and V_n at a conversion level. For a vector a of a block (K,t,e) we write supp a ⊆ [0,s) if
   ξ_i(a) = 0 for i ≥ s, and |a|_ξ = (Σ_{i≥1}|ξ_i(a)|²)^{1/2}."

Lean:
* `HTower.vec n p` is the vector `p(T_n)e_n`. Every vector of `K_n` is `vec n p` for a polynomial `p` of degree
  `< d_n` (`exists_vec`), and the coefficients of `p` are its coordinates `ξ_i` (`repr_vec`). So "`supp a ⊆ [0,s)`"
  is "`deg p < s`", and a polynomial in `T_n` acts by multiplication (`aeval_vec`).
* `HTower.xiNorm n a` is `|a|_ξ`; `xiNorm_vec` computes it from the coefficients.
* `SepLevel.Jm`, `Jp`, `N`, `g`, `κ` are `J_−^{(n)}`, `J_+^{(n)}`, `N_n`, `g_n`, `κ_n`; the field `B` is `B_n`.
* Lemma A.3(a), (b) are `SepLevel.Jm_vec`, `SepLevel.Jp_vec`, `BCNRData.V_vec_conv`, `BCNRData.U_vec`;
  `SepLevel.V_vec` is their consequence for `V_n`.
* `BCNRData 𝔗` is the content of (B1), (B2) as data (`IsBCNRTower.exists_data`); `BCNRData.U` is `U_n`.
* `BCNRData.comp ω h : K_{m₀} → K_m` is the composite `Φ_{m−1} ⋯ Φ_{m₀}` of Lemma A.6(b), with `Φ_j = U_j` if
  `ω j = true` and `Φ_j = V_j` if `ω j = false`. `comp_false`: the composite of the `V_j` is `V_{m,m₀}`.
* `BCNRData.uSeq`, `gPoly`: `u_n` and `g_n` as functions of `n`, for products over levels.
-/
import StatementAppendix
import InvSubset.IH.Tower.Limit
import InvSubset.Blocks.Hankel

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Vectors of a level as polynomials -/

namespace HTower

variable (𝔗 : HTower)

/-- `vec n p = p(T_n)e_n`. -/
def vec (n : ℕ) (p : ℂ[X]) : 𝔗.K n := aeval (𝔗.T n) p (𝔗.e n)

lemma aeval_vec (n : ℕ) (q p : ℂ[X]) : aeval (𝔗.T n) q (𝔗.vec n p) = 𝔗.vec n (q * p) := by
  rw [vec, vec, map_mul]; rfl

lemma vec_add (n : ℕ) (p q : ℂ[X]) : 𝔗.vec n (p + q) = 𝔗.vec n p + 𝔗.vec n q := by
  rw [vec, map_add]; rfl

lemma vec_C_mul (n : ℕ) (a : ℂ) (p : ℂ[X]) : 𝔗.vec n (C a * p) = a • 𝔗.vec n p := by
  rw [← aeval_vec, aeval_C, Algebra.algebraMap_eq_smul_one]; rfl

lemma vec_X_pow (n i : ℕ) : 𝔗.vec n (X ^ i) = (𝔗.T n ^ i) (𝔗.e n) := by
  rw [vec, map_pow, aeval_X]

lemma vec_eq_sum {n N : ℕ} {p : ℂ[X]} (hp : p.natDegree < N) :
    𝔗.vec n p = ∑ i ∈ Finset.range N, p.coeff i • (𝔗.T n ^ i) (𝔗.e n) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  simp only [vec, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul]; rfl

/-- The coefficients of `p` are the coordinates of `p(T_n)e_n` in the cyclic basis, if `deg p < d_n`. -/
lemma repr_vec {n : ℕ} {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (i : Fin (𝔗.d n)) :
    (𝔗.isBlock n).powBasis.repr (𝔗.vec n p) i = p.coeff i := by
  have h : 𝔗.vec n p = ∑ j : Fin (𝔗.d n), p.coeff j • (𝔗.isBlock n).powBasis j := by
    rw [𝔗.vec_eq_sum hp, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j • (𝔗.T n ^ j) (𝔗.e n))]
    exact Finset.sum_congr rfl fun j _ => by rw [IsBlock.powBasis_apply]
  rw [h, Basis.repr_sum_self]

/-- Every vector of `K_n` is `p(T_n)e_n` with `deg p < d_n`. -/
lemma exists_vec (n : ℕ) (a : 𝔗.K n) : ∃ p : ℂ[X], p.natDegree < 𝔗.d n ∧ 𝔗.vec n p = a := by
  have hd := 𝔗.one_le_d n
  set r := (𝔗.isBlock n).powBasis.repr a with hr
  refine ⟨∑ i : Fin (𝔗.d n), C (r i) * X ^ (i : ℕ), ?_, ?_⟩
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := 𝔗.d n - 1) _ _ fun i _ => ?_) (by omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.2; omega)
  · conv_rhs => rw [← (𝔗.isBlock n).powBasis.sum_repr a]
    rw [vec, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← vec, vec_C_mul, vec_X_pow, IsBlock.powBasis_apply]

/-- `ran T_n = ker ξ_0`, in one direction, for polynomials: if `p(0) = 0`, then `p(T_n)e_n ∈ ran T_n`. -/
lemma vec_mem_range {n : ℕ} {p : ℂ[X]} (hp : p.coeff 0 = 0) :
    𝔗.vec n p ∈ LinearMap.range (𝔗.T n).toLinearMap := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 hp
  refine ⟨𝔗.vec n q, ?_⟩
  have := 𝔗.aeval_vec n X q
  rwa [aeval_X] at this

/-- Every vector of `ran T_n` is `p(T_n)e_n` with `deg p < d_n` and `p(0) = 0`. -/
lemma exists_vec_of_mem_range {n : ℕ} {a : 𝔗.K n} (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    ∃ p : ℂ[X], p.natDegree < 𝔗.d n ∧ p.coeff 0 = 0 ∧ 𝔗.vec n p = a := by
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨q, -, rfl⟩ := 𝔗.exists_vec n b
  obtain ⟨p, hp, hpq⟩ := 𝔗.exists_vec n (𝔗.vec n (X * q))
  have hTq : 𝔗.vec n (X * q) = (𝔗.T n).toLinearMap (𝔗.vec n q) := by
    have := 𝔗.aeval_vec n X q
    rw [aeval_X] at this
    exact this.symm
  refine ⟨p, hp, ?_, hpq.trans hTq⟩
  -- the coordinate `ξ_0` vanishes on `ran T_n`
  have hd := 𝔗.one_le_d n
  have h0 := 𝔗.repr_vec hp ⟨0, hd⟩
  rw [hpq] at h0
  rw [← h0]
  have h1 : 𝔗.vec n (X * q) = ∑ i ∈ Finset.range (q.natDegree + 1),
      q.coeff i • (𝔗.T n ^ (i + 1)) (𝔗.e n) := by
    rw [← 𝔗.aeval_vec, 𝔗.vec_eq_sum (Nat.lt_succ_self _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, aeval_X, pow_succ']; rfl
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply]
  by_cases hi : i + 1 < 𝔗.d n
  · rw [show (𝔗.T n ^ (i + 1)) (𝔗.e n) = (𝔗.isBlock n).powBasis ⟨i + 1, hi⟩ by
      rw [IsBlock.powBasis_apply], Basis.repr_self, Finsupp.single_eq_of_ne (by simp), smul_zero]
  · rw [(𝔗.isBlock n).pow_apply_eq_zero (not_lt.1 hi), map_zero, Finsupp.zero_apply, smul_zero]

/-- `|a|_ξ = (Σ_{i≥1} |ξ_i(a)|²)^{1/2}`. -/
def xiNorm (n : ℕ) (a : 𝔗.K n) : ℝ :=
  Real.sqrt (∑ i : Fin (𝔗.d n), if (i : ℕ) = 0 then 0 else ‖(𝔗.isBlock n).powBasis.repr a i‖ ^ 2)

lemma xiNorm_nonneg (n : ℕ) (a : 𝔗.K n) : 0 ≤ 𝔗.xiNorm n a := Real.sqrt_nonneg _

/-- `|p(T_n)e_n|_ξ² = Σ_{i≥1} |p_i|²`, for `deg p < d_n`. -/
lemma xiNorm_vec {n : ℕ} {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    𝔗.xiNorm n (𝔗.vec n p) =
      Real.sqrt (∑ i ∈ Finset.range (𝔗.d n), if i = 0 then 0 else ‖p.coeff i‖ ^ 2) := by
  rw [xiNorm, ← Fin.sum_univ_eq_sum_range (fun i => if i = 0 then (0 : ℝ) else ‖p.coeff i‖ ^ 2)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [𝔗.repr_vec hp]

end HTower

/-! ### Separation levels -/

namespace SepLevel

variable {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n)

/-- `J_−^{(n)}` -/
def Jm : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K (n + 1) := L.grid.J 0

/-- `J_+^{(n)}` -/
def Jp : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K (n + 1) := L.grid.J 1

/-- `N_n = d_n P^{(n)}` -/
def N : ℕ := 𝔗.d n * L.P

/-- `g_n(z) = −λ_n^{-1} z^{P^{(n)}−1} + u_n^{-3} z^{N_n}` -/
def g : ℂ[X] := C (-(L.lam : ℂ)⁻¹) * X ^ (L.P - 1) + C ((L.u : ℂ) ^ 3)⁻¹ * X ^ L.N

/-- `κ_n = Σ_i ‖ξ_i‖` -/
def κ : ℝ := ∑ i, ‖L.ξ i‖

/-- `d_{n+1} = 2N_n` -/
lemma d_succ : 𝔗.d (n + 1) = 2 * L.N := by
  have h := finrank_eq_card_basis L.grid.φ.toBasis
  rw [𝔗.finrank_K, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [h, N]; ring

/-- `V_n = (J_− + J_+)/√2` -/
lemma V_apply (v : 𝔗.K n) :
    𝔗.V n v = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (L.Jm v + L.Jp v) := L.V_eq v

/-- **Lemma A.3(a)** at a separation level: `J_−^{(n)}` keeps the coordinates in the cyclic basis. -/
lemma Jm_vec {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) : L.Jm (𝔗.vec n q) = 𝔗.vec (n + 1) q := by
  rw [𝔗.vec_eq_sum hq, 𝔗.vec_eq_sum hq, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := L.grid.copy 0 i (Finset.mem_range.1 hi)
  simp only [chainVec, Fin.val_zero, zero_mul, zero_add, Matrix.cons_val_zero, Complex.ofReal_one,
    one_smul] at h
  rw [map_smul, h]; rfl

/-- **Lemma A.3(b)**: `J_+^{(n)}` moves the coordinates by `N_n` places and multiplies them by `u_n^{-3}`. -/
lemma Jp_vec {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) :
    L.Jp (𝔗.vec n q) = ((L.u : ℂ) ^ 3)⁻¹ • 𝔗.vec (n + 1) (X ^ L.N * q) := by
  have hu : (L.u : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast L.u_pos.ne')
  rw [← 𝔗.aeval_vec, 𝔗.vec_eq_sum hq, 𝔗.vec_eq_sum hq, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := L.grid.copy 1 i (Finset.mem_range.1 hi)
  simp only [chainVec, Fin.val_one, one_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_pow] at h
  have h2 : aeval (𝔗.T (n + 1)) ((X : ℂ[X]) ^ L.N) ((𝔗.T (n + 1) ^ i) (𝔗.e (n + 1))) =
      (L.u : ℂ) ^ 3 • L.Jp ((𝔗.T n ^ i) (𝔗.e n)) := by
    refine Eq.trans ?_ h
    rw [map_pow, aeval_X, pow_add]; rfl
  rw [map_smul, map_smul, h2, smul_comm (((L.u : ℂ) ^ 3)⁻¹), smul_smul (((L.u : ℂ) ^ 3)⁻¹),
    inv_mul_cancel₀ hu, one_smul]

/-- `V_n` in the cyclic bases: multiplication by `(1 + u_n^{-3}z^{N_n})/√2`. -/
lemma V_vec {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) :
    𝔗.V n (𝔗.vec n q) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      𝔗.vec (n + 1) ((1 + C ((L.u : ℂ) ^ 3)⁻¹ * X ^ L.N) * q) := by
  rw [L.V_apply, L.Jm_vec hq, L.Jp_vec hq, add_mul, one_mul, mul_assoc, HTower.vec_add,
    HTower.vec_C_mul]

end SepLevel

/-! ### The towers of the appendix -/

/-- The content of (B1) and (B2), as data. -/
structure BCNRData (𝔗 : HTower) where
  sep : ∀ n, n % 3 ≠ 2 → SepLevel 𝔗 n
  conv_e : ∀ n, n % 3 = 2 → 𝔗.e (n + 1) = 𝔗.V n (𝔗.e n)
  conv_pow : ∀ n, n % 3 = 2 → ∀ i < 𝔗.d n,
    (𝔗.T (n + 1) ^ i) (𝔗.V n (𝔗.e n)) = 𝔗.V n ((𝔗.T n ^ i) (𝔗.e n))

theorem IsBCNRTower.exists_data {𝔗 : HTower} (h : IsBCNRTower 𝔗) : Nonempty (BCNRData 𝔗) :=
  ⟨⟨fun n hn => (h.1 n hn).some, fun n hn => (h.2 n hn).1, fun n hn => (h.2 n hn).2⟩⟩

namespace BCNRData

variable {𝔗 : HTower} (𝔅 : BCNRData 𝔗)

/-- `U_n`: the isometry `J_−^{(n)}` at a separation level, and `V_n` at a conversion level. -/
def U (n : ℕ) : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K (n + 1) :=
  if h : n % 3 = 2 then 𝔗.V n else (𝔅.sep n h).Jm

lemma U_sep {n : ℕ} (h : n % 3 ≠ 2) : 𝔅.U n = (𝔅.sep n h).Jm := dite_eq_right h

lemma U_conv {n : ℕ} (h : n % 3 = 2) : 𝔅.U n = 𝔗.V n := dite_eq_left h

include 𝔅 in
/-- **Lemma A.3(a)** at a conversion level, from (B2). -/
lemma V_vec_conv {n : ℕ} (h : n % 3 = 2) {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) :
    𝔗.V n (𝔗.vec n q) = 𝔗.vec (n + 1) q := by
  rw [𝔗.vec_eq_sum hq, 𝔗.vec_eq_sum hq, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, 𝔅.conv_e n h, 𝔅.conv_pow n h i (Finset.mem_range.1 hi)]

/-- **Lemma A.3(a)**: `U_n` keeps the coordinates in the cyclic basis, at every level. -/
lemma U_vec (n : ℕ) {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) : 𝔅.U n (𝔗.vec n q) = 𝔗.vec (n + 1) q := by
  by_cases h : n % 3 = 2
  · rw [𝔅.U_conv h, 𝔅.V_vec_conv h hq]
  · rw [𝔅.U_sep h, (𝔅.sep n h).Jm_vec hq]

/-- The composite `Φ_{m−1} ⋯ Φ_{m₀} : K_{m₀} → K_m` of Lemma A.6(b), where `Φ_j` is `U_j` if `ω j = true` and
`V_j` if `ω j = false`. -/
def comp (ω : ℕ → Bool) {m₀ m : ℕ} (h : m₀ ≤ m) : 𝔗.K m₀ →ₗᵢ[ℂ] 𝔗.K m :=
  Nat.leRec (motive := fun m _ => 𝔗.K m₀ →ₗᵢ[ℂ] 𝔗.K m) LinearIsometry.id
    (fun m _ Φ => (if ω m then 𝔅.U m else 𝔗.V m).comp Φ) h

@[simp] lemma comp_self (ω : ℕ → Bool) {m : ℕ} (v : 𝔗.K m) : 𝔅.comp ω (le_refl m) v = v := by
  rw [comp, Nat.leRec_self]; rfl

lemma comp_succ (ω : ℕ → Bool) {m₀ m : ℕ} (h : m₀ ≤ m) (v : 𝔗.K m₀) :
    𝔅.comp ω (Nat.le_succ_of_le h) v = (if ω m then 𝔅.U m else 𝔗.V m) (𝔅.comp ω h v) := by
  rw [comp, Nat.leRec_succ]; rfl

lemma comp_comp (ω : ℕ → Bool) {m₀ m k : ℕ} (h : m₀ ≤ m) (h' : m ≤ k) (v : 𝔗.K m₀) :
    𝔅.comp ω h' (𝔅.comp ω h v) = 𝔅.comp ω (h.trans h') v := by
  induction k, h' using Nat.le_induction with
  | base => rw [comp_self]
  | succ k hk ih => rw [comp_succ _ _ hk, ih, ← comp_succ]

/-- The composite depends only on the signs at the levels `m₀ ≤ j < m`. -/
lemma comp_congr {ω ω' : ℕ → Bool} {m₀ m : ℕ} (h : m₀ ≤ m) (hω : ∀ j, m₀ ≤ j → j < m → ω j = ω' j)
    (v : 𝔗.K m₀) : 𝔅.comp ω h v = 𝔅.comp ω' h v := by
  induction m, h using Nat.le_induction with
  | base => rw [comp_self, comp_self]
  | succ k hk ih =>
    rw [comp_succ _ _ hk, comp_succ _ _ hk, ih fun j h1 h2 => hω j h1 (h2.trans (Nat.lt_succ_self k)),
      hω k hk (Nat.lt_succ_self k)]

/-- With `V_j` at every level the composite is `V_{m,m₀}`. -/
lemma comp_false {m₀ m : ℕ} (h : m₀ ≤ m) (v : 𝔗.K m₀) :
    𝔅.comp (fun _ => false) h v = 𝔗.Vmn h v := by
  induction m, h using Nat.le_induction with
  | base => rw [comp_self, HTower.Vmn_self]
  | succ k hk ih => rw [comp_succ _ _ hk, ih, HTower.Vmn_succ _ hk]; rfl

/-- `u_n` as a function of `n` (`1` at the conversion levels, where the paper has no `u_n`). -/
def uSeq (n : ℕ) : ℝ := if h : n % 3 = 2 then 1 else (𝔅.sep n h).u

lemma uSeq_sep {n : ℕ} (h : n % 3 ≠ 2) : 𝔅.uSeq n = (𝔅.sep n h).u := dite_eq_right h

/-- `g_n` as a function of `n` (`0` at the conversion levels, where the paper has no `g_n`). -/
def gPoly (n : ℕ) : ℂ[X] := if h : n % 3 = 2 then 0 else (𝔅.sep n h).g

lemma gPoly_sep {n : ℕ} (h : n % 3 ≠ 2) : 𝔅.gPoly n = (𝔅.sep n h).g := dite_eq_right h

end BCNRData

end InvSubset
