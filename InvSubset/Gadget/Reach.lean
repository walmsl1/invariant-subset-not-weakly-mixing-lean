/-
InvSubset/Gadget/Reach.lean — Proposition 4.6 (e), reach.

The compactness argument (`reach_of_qual'`, `rescale'`) is adapted from
`anthropics/formal-math`, `isp-hilbert-spaces/Minimal/Lemma2Reach.lean` (`reach_of_qual`,
`rescale_phase`), whose header reads:

  Copyright (c) 2026 Anthropic, PBC. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  SPDX-License-Identifier: Apache-2.0

It is modified here to produce polynomials (with a degree bound, a coefficient bound and a norm
bound) in place of elements of the algebra `I₁(S)`. See `NOTICE`.

Paper labels: `lem:multigroup` (Lemma 4.4), `prop:gadget` (Proposition 4.6), `eq:u` (4.15).

Paper (`inverse_hyp.tex`), Proposition 4.6:

  "(e) Reach. For every θ' > 0 there is μ > 0 with the following property. If v,w ∈ E satisfy
   ‖v‖,‖w‖ ≤ 2 and ‖√2J_−^*v‖, ‖√2J_+^*w‖ ≥ ½, then there is g ∈ z²ℂ[z] of degree less than 3dP with
   |g|₁ ≤ θ', ‖g(S)‖ ≤ 1, and Re⟨g(S)v,w⟩ ≥ μ."

  Proof of (e) (which follows [BCNR, Proposition 3.1, Step 5]): "Number the chain basis by h_k,
   k = rP+i (0 ≤ k < 3dP), so that ran S^k = span{h_j : j ≥ k}, and put k_0 = (d−1)P+1. Every chain
   vector of index at least k_0 is orthogonal to J_−K: in group − a head vector h_{j,i} has i+j < d,
   hence index at most (d−1)P; the other chain vectors of group − are multiples of gap coordinates;
   and the chain vectors of groups + and 0 lie in the span of their own coordinates, by Lemma 4.4(d).
   […] On the other hand J_+K = span{h_{d,i} : i < d} and these vectors have indices at least
   dP ≥ k_0+1, so J_+K ⊆ ran S^{k_0+1}. […] Since J_−^*v ≠ 0, the vector v is not orthogonal to J_−K,
   so the smallest index k with v_k ≠ 0 satisfies k < k_0. […] Consequently
     {g(S)v : g ∈ z²ℂ[z]} = S²(ran S^k) = ran S^{k+2} ⊇ ran S^{k_0+1} ⊇ J_+K.
   So there is a polynomial in z²ℂ[z] whose value at S maps v to J_+J_+^*w. Its residue modulo z^{3dP}
   has the same value at S; multiplying this residue by a sufficiently small positive number we obtain
   g_{v,w} […]. The set 𝒦 […] is compact […]; choose a finite subcover […], and put
   μ = ½ min_i μ_{v_i,w_i} > 0."

Lean (DEVIATIONS, Gadget F6): the inclusion `{g(S)v : g ∈ z²ℂ[z]} ⊇ span{S^m h_{0,0} : m ≥ k+2}` is
proved by downward induction on `m` (`reach_algebra`); the compactness step uses an increasing cover by
the open sets `U_n = {(v,w) : ∃ g admissible, Re⟨g(S)v,w⟩ > 1/(n+1)}` in place of `½ min μ_{v_i,w_i}`
(as in formal-math). The paper's `Re⟨g(S)v, w⟩` is Mathlib's `(⟪w, g(S) v⟫_ℂ).re`; `√2 J_±^*` are
`SepParams.Wp`, `SepParams.Wm`. No condition (4.15) is needed.
-/
import InvSubset.Gadget.Separation
import InvSubset.Gadget.Poly

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Gadget

open Grid

/-! ### The algebra in an abstract block -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `{g(S)v : g ∈ z²ℂ[z]}`, as a submodule. -/
def polyOrbit (S : E →L[ℂ] E) (v : E) : Submodule ℂ E where
  carrier := {y | ∃ g : ℂ[X], X ^ 2 ∣ g ∧ aeval S g v = y}
  add_mem' := by
    rintro _ _ ⟨g₁, h₁, rfl⟩ ⟨g₂, h₂, rfl⟩
    exact ⟨g₁ + g₂, dvd_add h₁ h₂, by rw [map_add, ContinuousLinearMap.add_apply]⟩
  zero_mem' := ⟨0, dvd_zero _, by simp⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    refine ⟨C c * g, dvd_mul_of_dvd_right hg _, ?_⟩
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      ContinuousLinearMap.smul_apply]

lemma pow_mem_polyOrbit (S : E →L[ℂ] E) (v : E) {n : ℕ} (hn : 2 ≤ n) :
    (S ^ n) v ∈ polyOrbit S v :=
  ⟨X ^ n, pow_dvd_pow X hn, by rw [map_pow, aeval_X]⟩

/-- **The algebra of the proof of (e)** (BCNR Step 5), in an abstract block `(E, S, h)` of dimension `N`: if the first
nonzero coordinate of `v` in the basis `S^j h` has index `k`, then `S^m h ∈ {g(S)v : g ∈ z²ℂ[z]}`
for every `m ≥ k + 2` (i.e. `ran S^{k+2} ⊆ {g(S)v}`). -/
theorem reach_algebra {S : E →L[ℂ] E} {h : E} {N : ℕ} (hb : IsBlock S h N) (v : E) {k : ℕ}
    (hk : k < N) (hzero : ∀ j : Fin N, (j : ℕ) < k → xi hb j v = 0)
    (hk0 : xi hb ⟨k, hk⟩ v ≠ 0) : ∀ m, k + 2 ≤ m → (S ^ m) h ∈ polyOrbit S v := by
  suffices H : ∀ n, ∀ m, N - m = n → k + 2 ≤ m → (S ^ m) h ∈ polyOrbit S v from
    fun m hm => H _ m rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hnm hm
  by_cases hmN : N ≤ m
  · rw [pow_eq_zero_of_le hmN hb.2.2.1, ContinuousLinearMap.zero_apply]
    exact Submodule.zero_mem _
  set Mv := polyOrbit S v
  have hv : (S ^ (m - k)) v = ∑ j : Fin N, xi hb j v • (S ^ (m - k + j)) h := by
    conv_lhs => rw [← sum_xi hb v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← ContinuousLinearMap.mul_apply, ← pow_add]
  have hrest : ∑ j ∈ Finset.univ.erase (⟨k, hk⟩ : Fin N), xi hb j v • (S ^ (m - k + j)) h ∈ Mv := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hjk : (j : ℕ) ≠ k := fun h' => (Finset.mem_erase.1 hj).1 (Fin.ext h')
    by_cases hlt : (j : ℕ) < k
    · rw [hzero j hlt, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (ih (N - (m - k + j)) (by omega) _ rfl (by omega))
  have hfull : (S ^ (m - k)) v ∈ Mv := pow_mem_polyOrbit S v (by omega)
  rw [hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin N))] at hfull
  have h1 := Submodule.sub_mem _ hfull hrest
  rw [add_sub_cancel_right, show m - k + k = m by omega] at h1
  have h2 := Submodule.smul_mem _ (xi hb ⟨k, hk⟩ v)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hk0, one_smul] at h2

end Abstract

/-! ### The compactness argument (adapted from formal-math `reach_of_qual`) -/

section Compact

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Admissible polynomials: `g ∈ z²ℂ[z]`, `deg g < N`, `|g|₁ ≤ θ'`, `‖g(S)‖ ≤ 1`. -/
def Admissible (S : E →L[ℂ] E) (N : ℕ) (θ' : ℝ) (g : ℂ[X]) : Prop :=
  X ^ 2 ∣ g ∧ g.natDegree < N ∧ l1 g ≤ θ' ∧ ‖aeval S g‖ ≤ 1

/-- Rescaling (cf. formal-math `rescale_phase`): from `g ∈ z²ℂ[z]` with `⟪w, g(S)v⟫ ≠ 0`, reduction
modulo `z^N` and multiplication by a small multiple of `conj ⟪w, g(S)v⟫` give an admissible `g'`
with `Re⟪w, g'(S)v⟫ > 0`. -/
lemma rescale' {S : E →L[ℂ] E} {N : ℕ} (hN : 0 < N) (hSN : S ^ N = 0) {θ' : ℝ} (hθ' : 0 < θ')
    {g : ℂ[X]} (hg : X ^ 2 ∣ g) {v w : E} (hw : ⟪w, aeval S g v⟫_ℂ ≠ 0) :
    ∃ g', Admissible S N θ' g' ∧ 0 < (⟪w, aeval S g' v⟫_ℂ).re := by
  set g₁ := ptrunc N g
  have hg₁S : aeval S g₁ = aeval S g := aeval_ptrunc hSN g
  set c := ⟪w, aeval S g v⟫_ℂ with hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hw
  have hl := Grid.l1_nonneg g₁
  set r : ℝ := min (θ' / (‖c‖ * (l1 g₁ + 1))) (1 / (‖c‖ * (‖aeval S g₁‖ + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨C ((r : ℂ) * conj c) * g₁, ⟨dvd_mul_of_dvd_right (X_pow_dvd_ptrunc hg) _,
    (natDegree_C_mul_le _ _).trans_lt (natDegree_ptrunc_lt hN g), ?_, ?_⟩, ?_⟩
  · rw [l1_C_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, Complex.norm_conj]
    have h1 : r ≤ θ' / (‖c‖ * (l1 g₁ + 1)) := min_le_left _ _
    have h2 : r * ‖c‖ * (l1 g₁ + 1) ≤ θ' := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith
  · rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, Complex.norm_conj]
    have h1 : r ≤ 1 / (‖c‖ * (‖aeval S g₁‖ + 1)) := min_le_right _ _
    have h2 : r * ‖c‖ * (‖aeval S g₁‖ + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith [norm_nonneg (aeval S g₁), mul_pos hr0 hc0]
  · rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      ContinuousLinearMap.smul_apply, inner_smul_right, hg₁S, ← hc, mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- **The compactness argument** (adapted from formal-math `reach_of_qual`): if `Pm v ≠ 0` and
`Pp w ≠ 0` imply `⟪w, g(S)v⟫ ≠ 0` for some `g ∈ z²ℂ[z]`, then for every `θ' > 0` there is `μ > 0`
such that `‖v‖, ‖w‖ ≤ 2`, `‖Pm v‖, ‖Pp w‖ ≥ ½` give an admissible `g` with `Re⟪w, g(S)v⟫ ≥ μ`. -/
theorem reach_of_qual' (S : E →L[ℂ] E) {N : ℕ} (hN : 0 < N) (hSN : S ^ N = 0) (Pm Pp : E →L[ℂ] F)
    (h : ∀ v w : E, Pm v ≠ 0 → Pp w ≠ 0 → ∃ g : ℂ[X], X ^ 2 ∣ g ∧ ⟪w, aeval S g v⟫_ℂ ≠ 0)
    {θ' : ℝ} (hθ' : 0 < θ') :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v w : E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Pm v‖ → 1 / 2 ≤ ‖Pp w‖ →
      ∃ g, Admissible S N θ' g ∧ μ ≤ (⟪w, aeval S g v⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ g, Admissible S N θ' g ∧ 1 / ((n : ℝ) + 1) < (⟪z.2, aeval S g z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨g, hg, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, aeval S g z.1⟫_ℂ).re}, fun y hy => ⟨g, hg, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨g, hg, hz⟩
    exact ⟨g, hg, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_setOf_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_setOf_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨g, hg, hw⟩ := h _ _ h1' h2'
    obtain ⟨g', hg', hpos⟩ := rescale' hN hSN hθ' hg hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, g', hg', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun v w hv hw h1 h2 => ?_⟩
  obtain ⟨g, hg, hlt⟩ :=
    hn (show (v, w) ∈ A from ⟨⟨by simpa using hv, by simpa using hw⟩, h1, h2⟩)
  exact ⟨g, hg, hlt.le⟩

end Compact

/-! ### Proposition 4.6 (e) -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

namespace SepParams

variable (Q : SepParams K)

/-- `h_{0,0} = J_− e`. -/
abbrev h00 : Q.E := Q.mg.grid.chain 0 0

lemma isBlock_S : IsBlock Q.S Q.h00 (3 * Q.d * Q.P) := by
  have := Q.mg.grid.isBlock_S
  simpa [mul_assoc] using this

lemma S_pow_h00 (j : ℕ) : (Q.S ^ j) Q.h00 = Q.mg.grid.chain (j / Q.P) (j % Q.P) := by
  have hP : 0 < Q.P := by have := Q.P_ge; omega
  have := Q.mg.grid.S_pow_chain_zero (j / Q.P) (j % Q.P) (by simpa using Nat.mod_lt j hP)
  rw [show j / Q.P * Q.mg.grid.c + j % Q.P = j from Nat.div_add_mod' j Q.P] at this
  exact this

/-- The coordinates of the groups `+` and `0` are orthogonal to `J_−K`. -/
lemma adjoint_Jm_groupSpan {g : ℕ} (hg : 1 ≤ g) {x : Q.E} (hx : x ∈ Q.mg.groupSpan g) :
    ContinuousLinearMap.adjoint Q.Jm x = 0 := by
  have hle : Q.mg.groupSpan g ≤ LinearMap.ker (ContinuousLinearMap.adjoint Q.Jm).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, i, hj, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine Q.mg.adjoint_Jg_phi_of_not (Or.inl ?_)
    have := Q.isBlock.1
    simp only [mg_d, zero_mul]
    nlinarith
  simpa using hle hx

/-- **First fact of the proof of (e)**: every chain vector of index `≥ k_0 = (d−1)P + 1` is orthogonal to
`J_−K`. -/
theorem adjoint_Jm_S_pow {j : ℕ} (hj : (Q.d - 1) * Q.P + 1 ≤ j) :
    ContinuousLinearMap.adjoint Q.Jm ((Q.S ^ j) Q.h00) = 0 := by
  have hd := Q.isBlock.1
  have hP2 := Q.P_ge
  rw [Q.S_pow_h00]
  set r := j / Q.P
  set i := j % Q.P
  have hiP : i < Q.P := Nat.mod_lt j (by omega)
  have hrj : r * Q.P + i = j := Nat.div_add_mod' j Q.P
  by_cases hrd : Q.d ≤ r
  · -- groups `+` and `0` (or past the end)
    by_cases hrs : r < Q.mg.grid.rs
    · obtain ⟨g, jj, hg, hjj, hr⟩ := Q.mg.row_decomp hrs
      have hg1 : 1 ≤ g := by
        by_contra h0
        have : g = 0 := by omega
        subst this; simp only [mg_d, zero_mul, zero_add] at hr; simp only [mg_d] at hjj; omega
      rw [hr]
      exact Q.adjoint_Jm_groupSpan hg1 (Q.mg.chain_mem_groupSpan hg jj hjj i)
    · rw [Q.mg.grid.chain_of_rs_le i (by omega), map_zero]
  · -- the last row of group `−`, columns `i ≥ 1`: a gap vector
    have hr : r = Q.d - 1 := by
      by_contra hne
      have : r + 1 ≤ Q.d - 1 := by omega
      have : (r + 1) * Q.P ≤ (Q.d - 1) * Q.P := Nat.mul_le_mul_right _ this
      nlinarith
    have hi1 : 1 ≤ i := by
      rw [hr] at hrj; omega
    have hgap := Q.mg.chain_gap (g := 0) (j := Q.d - 1) (i := i) (by simp) (by simp; omega)
      (by simp; omega) (by simpa using hiP)
    simp only [mg_d, zero_mul, zero_add] at hgap
    rw [hr, hgap, map_smul, Q.mg.adjoint_Jg_phi_of_not, smul_zero]
    by_cases hd1 : Q.d = 1
    · right; simp only [mg_d]; omega
    · left; simp only [mg_d, zero_mul]; omega

/-- **Second fact of the proof of (e)**: `J_+K ⊆ span{S^m h_{0,0} : m ≥ dP}`, so `J_+K` lies in every
`S`-invariant subspace containing `S^m h_{0,0}` for all `m ≥ dP`. -/
theorem Jp_mem_of_pow_mem {M : Submodule ℂ Q.E} (hM : ∀ m, Q.d * Q.P ≤ m → (Q.S ^ m) Q.h00 ∈ M)
    (x : K) : Q.Jp x ∈ M := by
  have hd := Q.isBlock.1
  have hP := Q.P_ge
  rw [← sum_xi Q.isBlock x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hs : (Q.mg.s 1 : ℂ) ≠ 0 := by exact_mod_cast (Q.mg.s_pos 1 (by norm_num)).ne'
  have hchain := Q.mg.chain_copy (g := 1) (i := i) (by norm_num) (by simp)
  have hpow := Q.mg.grid.S_pow_chain_zero (1 * Q.d) i (by simp; omega)
  simp only [mg_d, mg_t, mg_e] at hchain
  have : Q.Jp ((Q.t ^ (i : ℕ)) Q.e) = (Q.mg.s 1 : ℂ)⁻¹ • (Q.S ^ (1 * Q.d * Q.P + i)) Q.h00 := by
    rw [show 1 * Q.d * Q.P + i = 1 * Q.d * Q.mg.grid.c + i from rfl, hpow, hchain, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (hM _ (by nlinarith))

/-- **Proposition 4.6 (e)**, qualitative form: if `J_−^*v ≠ 0` and `J_+^*w ≠ 0`, some
`g ∈ z²ℂ[z]` has `⟪w, g(S)v⟫ ≠ 0` (indeed `g(S)v = J_+J_+^*w`). -/
theorem reach_qual (v w : Q.E) (hv : ContinuousLinearMap.adjoint Q.Jm v ≠ 0)
    (hw : ContinuousLinearMap.adjoint Q.Jp w ≠ 0) :
    ∃ g : ℂ[X], X ^ 2 ∣ g ∧ ⟪w, aeval Q.S g v⟫_ℂ ≠ 0 := by
  have hd := Q.isBlock.1
  have hP := Q.P_ge
  have hb := Q.isBlock_S
  set N := 3 * Q.d * Q.P
  set k0 := (Q.d - 1) * Q.P + 1
  have hk0N : k0 < N := by
    show (Q.d - 1) * Q.P + 1 < 3 * Q.d * Q.P
    have : (Q.d - 1) * Q.P ≤ Q.d * Q.P := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  -- the first nonzero coordinate of `v` has index `< k_0`
  have hex : ∃ j, ∃ hj : j < N, xi hb ⟨j, hj⟩ v ≠ 0 ∧ j < k0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    rw [← sum_xi hb v, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    by_cases hj : (j : ℕ) < k0
    · by_cases hx : xi hb j v = 0
      · rw [hx, zero_smul]
      · exact absurd hj (not_lt.2 (hcon j j.2 hx))
    · rw [Q.adjoint_Jm_S_pow (by omega), smul_zero]
  classical
  let k := Nat.find (show ∃ j, ∃ hj : j < N, xi hb ⟨j, hj⟩ v ≠ 0 from
    let ⟨j, hj, h1, _⟩ := hex; ⟨j, hj, h1⟩)
  obtain ⟨hkN, hk0⟩ := Nat.find_spec (show ∃ j, ∃ hj : j < N, xi hb ⟨j, hj⟩ v ≠ 0 from
    let ⟨j, hj, h1, _⟩ := hex; ⟨j, hj, h1⟩)
  have hkk0 : k < k0 := by
    obtain ⟨j, hj, h1, h2⟩ := hex
    exact lt_of_le_of_lt (Nat.find_min' _ ⟨hj, h1⟩) h2
  have hzero : ∀ j : Fin N, (j : ℕ) < k → xi hb j v = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min _ hj ⟨j.2, hne⟩
  have hmem := reach_algebra hb v hkN hzero hk0
  have hJ : Q.Jp (ContinuousLinearMap.adjoint Q.Jp w) ∈ polyOrbit Q.S v :=
    Q.Jp_mem_of_pow_mem (fun m hm => hmem m (by
      have : (Q.d - 1) * Q.P + Q.P = Q.d * Q.P := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
      omega)) _
  obtain ⟨g, hg, hgv⟩ := hJ
  refine ⟨g, hg, ?_⟩
  rw [hgv, ← ContinuousLinearMap.adjoint_inner_left]
  exact fun h0 => hw (inner_self_eq_zero.1 h0)

/-- **Proposition 4.6 (e)** (reach): for every `θ' > 0` there is `μ > 0` such that if
`‖v‖, ‖w‖ ≤ 2` and `‖√2 J_−^* v‖, ‖√2 J_+^* w‖ ≥ ½`, then some `g ∈ z²ℂ[z]` of degree `< 3dP` has
`|g|₁ ≤ θ'`, `‖g(S)‖ ≤ 1` and `Re⟨g(S)v, w⟩ ≥ μ`. -/
theorem reach {θ' : ℝ} (hθ' : 0 < θ') :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v w : Q.E, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Q.Wm v‖ → 1 / 2 ≤ ‖Q.Wp w‖ →
      ∃ g : ℂ[X], X ^ 2 ∣ g ∧ g.natDegree < 3 * Q.d * Q.P ∧ l1 g ≤ θ' ∧ ‖aeval Q.S g‖ ≤ 1 ∧
        μ ≤ (⟪w, aeval Q.S g v⟫_ℂ).re := by
  have hd := Q.isBlock.1
  have hP := Q.P_ge
  have hN : 0 < 3 * Q.d * Q.P := Nat.mul_pos (Nat.mul_pos (by norm_num) hd) (by omega)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual' Q.S hN Q.isBlock_S.2.2.1 Q.Wm Q.Wp
    (fun v w hv hw => Q.reach_qual v w
      (fun h0 => hv (by rw [Wm, ContinuousLinearMap.smul_apply, h0, smul_zero]))
      (fun h0 => hw (by rw [Wp, ContinuousLinearMap.smul_apply, h0, smul_zero]))) hθ'
  exact ⟨μ, hμ, fun v w hv hw h1 h2 => by
    obtain ⟨g, ⟨h1g, h2g, h3g, h4g⟩, h5g⟩ := hreach v w hv hw h1 h2
    exact ⟨g, h1g, h2g, h3g, h4g, h5g⟩⟩

end SepParams

end Gadget

end InvSubset
