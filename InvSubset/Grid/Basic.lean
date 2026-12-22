/-
InvSubset/Grid/Basic.lean — grids, the chain basis, the operators `S` and `D`.

Paper labels: `subsec:grids` (Section 4.1), "A separation lemma for several groups" (Section 4.2),
 "The separation grid with a small third copy" (Section 4.3), `eq:rec` (4.1).

Paper (`inverse_hyp.tex`), Section 4.1 "Grids" (the scheme of [BCNR, §2.b, §2.c]):

  "Fix a block (K,t,e) of dimension d, integers r_* ≥ 1 (the number of rows), ℓ ≥ 1, and
   c ≥ d+ℓ+1 (the row length), and a number ρ > 1. Let E be a Hilbert space with orthonormal
   basis φ_{r,i} (0 ≤ r < r_*, 0 ≤ i < c), the coordinates. Row r consists of a head, its first
   n_r coordinates (1 ≤ n_r ≤ d), and a gap, the others. Each row has a gap scale γ_r > 0, and we
   put g_{r,i} = γ_r ρ^i φ_{r,i}. The chain vectors h_{r,i} are defined row by row: in the gaps,
   h_{r,i} = g_{r,i} (n_r ≤ i < c); and each head is of one of two kinds.
   • A copy head has length n_r = d, an isometry J_r of K onto the span of the head coordinates,
     and a copy scale s_r > 0, and h_{r,i} = s_r J_r t^i e (0 ≤ i < d). Row 0 has a copy head, with
     copy scale 1.
   • A recursion head belongs to a row r ≥ 1, and has a polynomial a_r(z) = Σ_{j=0}^ℓ a_{r,j} z^j
     of degree at most ℓ (the zero polynomial is allowed) and a head scale Γ_r > 0, and
       h_{r,i} = Σ_{j=0}^ℓ a_{r,j} h_{r-1,i+j} + Γ_r φ_{r,i}   (0 ≤ i < n_r).        (4.1)
   […] The chain vectors form a basis of E, the chain basis. […] We put h_{r_*,i} = 0, and we also
   write h_k = h_{r,i} for k = rc+i. The operator S on E is defined by S h_k = h_{k+1}, that is,
   S h_{r,i} = h_{r,i+1} for i < c-1 and S h_{r,c-1} = h_{r+1,0}. Thus (E,S,h_{0,0}) is a block of
   dimension r_* c […], and S^c h_{r,i} = h_{r+1,i} [BCNR (2.2)]. We call S^c the row shift."

  "The comparison operator D leaves invariant the span of each head and of each gap; it acts as
   J_r t J_r^* on a copy head, as the truncated shift of weight 1 on a recursion head, and as the
   truncated shift of weight ρ on a gap [BCNR §2.c]."

[BCNR] is Badea, Calderaro, Noor and Reis, arXiv:2612.17942v1.

Lean representation (see DEVIATIONS, Grids G1–G4):
* `E = EuclideanSpace ℂ (Fin r_* × Fin c)`; `phi r i`, `chain r i` (= h_{r,i}) are total functions
  on `ℕ × ℕ`, equal to `0` outside `r < r_*, i < c`, so `h_{r_*,i} = 0` holds by definition.
* A copy head is given by a linear isometry `U : K →ₗᵢ ℂ^d` (automatically onto, `dim K = d`), and
  `J_r = place_r ∘ U`, where `place_r` puts `ℂ^d` on the first `d` coordinates of row `r`.
* The copy scale of row `0` is any positive number; the paper's `s_0 = 1` (which gives
  `‖h_{0,0}‖ = 1`) is imposed for the grids of Sections 4.2, 4.3 (`MGData.s_zero`).
* `S = Basis.constr` of the shift on the chain basis; `D = Σ_{copy heads} J_r t J_r^* + D_sh`, where
  `D_sh` is the weighted truncated shift on the coordinates outside the copy heads.
-/
import StatementAppendix

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Grid

/-! ### Blocks: the cyclic basis and its coordinate functionals -/

section BlockBasis

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- The basis `e, te, …, t^{d-1}e` of a block. -/
def blockBasis {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) : Basis (Fin d) ℂ K :=
  basisOfTopLeSpanOfCardEqFinrank (fun i : Fin d => (t ^ (i : ℕ)) e) hb.2.2.2.ge
    (by rw [Fintype.card_fin, hb.2.1])

omit [FiniteDimensional ℂ K] in
@[simp] lemma blockBasis_apply {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (i : Fin d) :
    blockBasis hb i = (t ^ (i : ℕ)) e := by
  simp [blockBasis]

/-- The coordinate functional `ξ_i` of the cyclic basis: `v = Σ_{i<d} ξ_i(v) t^i e`. -/
def xi {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (i : Fin d) : K →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((blockBasis hb).coord i)

lemma sum_xi {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (v : K) :
    ∑ i : Fin d, xi hb i v • (t ^ (i : ℕ)) e = v := by
  conv_rhs => rw [← (blockBasis hb).sum_repr v]
  simp [xi]

end BlockBasis

/-! ### Grid data -/

/-- The head of a row: a copy head (isometry `U : K → ℂ^d`, so `J_r = place_r ∘ U`, and copy scale
`s`), or a recursion head (length `n`, polynomial `a`, head scale `Γ`). -/
inductive Head (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] (d : ℕ) where
  | copy (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (s : ℝ)
  | recur (n : ℕ) (a : ℂ[X]) (Γ : ℝ)

end Grid

open Grid

/-- **A grid** (paper §4.1 = BCNR §2.b). Heads and gap scales are indexed by `ℕ`; only the values
at `r < rs` matter. -/
structure Grid (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] where
  t : K →L[ℂ] K
  e : K
  d : ℕ
  isBlock : IsBlock t e d
  /-- the number of rows `r_*` -/
  rs : ℕ
  ℓ : ℕ
  /-- the row length -/
  c : ℕ
  ρ : ℝ
  /-- gap scales -/
  γ : ℕ → ℝ
  head : ℕ → Head K d
  one_le_rs : 1 ≤ rs
  one_le_ℓ : 1 ≤ ℓ
  c_ge : d + ℓ + 1 ≤ c
  one_lt_ρ : 1 < ρ
  γ_pos : ∀ r < rs, 0 < γ r
  head_zero : ∃ U s, head 0 = .copy U s
  copy_pos : ∀ r < rs, ∀ U s, head r = .copy U s → 0 < s
  recur_ok : ∀ r < rs, ∀ n a Γ, head r = .recur n a Γ →
    1 ≤ r ∧ 1 ≤ n ∧ n ≤ d ∧ a.natDegree ≤ ℓ ∧ 0 < Γ

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable (G : Grid K)

/-- The space `E` of the grid, with the coordinates as orthonormal basis. -/
abbrev E : Type := EuclideanSpace ℂ (Fin G.rs × Fin G.c)

lemma d_pos : 1 ≤ G.d := G.isBlock.1

lemma d_lt_c : G.d < G.c := by have := G.c_ge; omega

lemma c_pos : 0 < G.c := by have := G.c_ge; omega

/-- The coordinate `φ_{r,i}` (`0` out of range). -/
def phi (r i : ℕ) : G.E :=
  if h : r < G.rs ∧ i < G.c then EuclideanSpace.single (⟨r, h.1⟩, ⟨i, h.2⟩) 1 else 0

lemma phi_of_lt {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) :
    G.phi r i = EuclideanSpace.single (⟨r, hr⟩, ⟨i, hi⟩) 1 := by
  simp [phi, hr, hi]

lemma phi_of_not {r i : ℕ} (h : ¬ (r < G.rs ∧ i < G.c)) : G.phi r i = 0 := by
  simp [phi, h]

lemma phi_fin (a : Fin G.rs × Fin G.c) : G.phi a.1 a.2 = EuclideanSpace.single a 1 := by
  rw [phi_of_lt G a.1.2 a.2.2]

lemma phi_apply {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) (a : Fin G.rs × Fin G.c) :
    G.phi r i a = if (a.1 : ℕ) = r ∧ (a.2 : ℕ) = i then 1 else 0 := by
  rw [phi_of_lt G hr hi]
  rcases a with ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
  simp [PiLp.single_apply, Prod.ext_iff]

lemma inner_phi_left {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) (x : G.E) :
    ⟪G.phi r i, x⟫_ℂ = x (⟨r, hr⟩, ⟨i, hi⟩) := by
  rw [phi_of_lt G hr hi, EuclideanSpace.inner_single_left]; simp

lemma norm_phi_le (r i : ℕ) : ‖G.phi r i‖ ≤ 1 := by
  by_cases h : r < G.rs ∧ i < G.c
  · rw [phi_of_lt G h.1 h.2]; simp
  · rw [phi_of_not G h]; simp

/-- The coordinates of row `r` within its first `d` places are orthonormal. -/
lemma orthonormal_phi_row {r : ℕ} (hr : r < G.rs) :
    Orthonormal ℂ (fun i : Fin G.d => G.phi r i) := by
  have h := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin G.rs × Fin G.c)).comp
    (fun i : Fin G.d => ((⟨r, hr⟩ : Fin G.rs), (⟨i, i.2.trans G.d_lt_c⟩ : Fin G.c)))
    (by intro i j hij; simp only [Prod.mk.injEq, Fin.mk.injEq] at hij; exact Fin.ext hij.2)
  convert h using 1
  ext1 i
  simp [phi_of_lt G hr (i.2.trans G.d_lt_c)]

/-! ### The isometries `J_r` -/

/-- `place_r : ℂ^d → E`, onto the first `d` coordinates of row `r`. -/
def place (r : ℕ) : EuclideanSpace ℂ (Fin G.d) →L[ℂ] G.E :=
  ∑ i : Fin G.d, (EuclideanSpace.proj i).smulRight (G.phi r i)

lemma place_apply (r : ℕ) (y : EuclideanSpace ℂ (Fin G.d)) :
    G.place r y = ∑ i : Fin G.d, y i • G.phi r i := by
  simp [place]

lemma inner_place {r : ℕ} (hr : r < G.rs) (y y' : EuclideanSpace ℂ (Fin G.d)) :
    ⟪G.place r y, G.place r y'⟫_ℂ = ⟪y, y'⟫_ℂ := by
  rw [place_apply, place_apply, (G.orthonormal_phi_row hr).inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

/-- `J_r = place_r ∘ U` for a copy head with isometry `U`. -/
def J (r : ℕ) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) : K →L[ℂ] G.E :=
  (G.place r).comp U.toContinuousLinearMap

lemma J_apply (r : ℕ) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v : K) :
    G.J r U v = G.place r (U v) := rfl

lemma inner_J {r : ℕ} (hr : r < G.rs) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v w : K) :
    ⟪G.J r U v, G.J r U w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [J_apply, J_apply, G.inner_place hr, U.inner_map_map]

lemma norm_J {r : ℕ} (hr : r < G.rs) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v : K) :
    ‖G.J r U v‖ = ‖v‖ := by
  have h := G.inner_J hr U v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖G.J r U v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (G.J r U v), norm_nonneg v, sq_nonneg (‖G.J r U v‖ - ‖v‖),
    sq_nonneg (‖G.J r U v‖ + ‖v‖)]

lemma opNorm_J_le {r : ℕ} (hr : r < G.rs) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) :
    ‖G.J r U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [G.norm_J hr]; simp

/-- `J_r^* J_r = I`. -/
lemma adjoint_J_J {r : ℕ} (hr : r < G.rs) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v : K) :
    ContinuousLinearMap.adjoint (G.J r U) (G.J r U v) = v := by
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, G.inner_J hr]

lemma U_surj (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (y : EuclideanSpace ℂ (Fin G.d)) :
    ∃ v, U v = y := by
  have h : finrank ℂ K = finrank ℂ (EuclideanSpace ℂ (Fin G.d)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, G.isBlock.2.1]
  exact ⟨(U.toLinearIsometryEquiv h).symm y, (U.toLinearIsometryEquiv h).apply_symm_apply y⟩

/-- Every head coordinate of a copy row is in the range of `J_r`. -/
lemma phi_eq_J {r i : ℕ} (hi : i < G.d) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) :
    ∃ v, G.J r U v = G.phi r i := by
  obtain ⟨v, hv⟩ := G.U_surj U (EuclideanSpace.single ⟨i, hi⟩ 1)
  refine ⟨v, ?_⟩
  rw [J_apply, hv, place_apply, Finset.sum_eq_single (⟨i, hi⟩ : Fin G.d)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-! ### Heads -/

/-- The head length `n_r` (`= d` for copy heads). -/
def n (r : ℕ) : ℕ :=
  match G.head r with
  | .copy _ _ => G.d
  | .recur m _ _ => m

lemma n_copy {r : ℕ} {U s} (h : G.head r = .copy U s) : G.n r = G.d := by simp [n, h]

lemma n_recur {r : ℕ} {m a Γ} (h : G.head r = .recur m a Γ) : G.n r = m := by simp [n, h]

lemma n_le_d {r : ℕ} (hr : r < G.rs) : G.n r ≤ G.d := by
  unfold n
  split
  · exact le_rfl
  · next m a Γ h => exact (G.recur_ok r hr m a Γ h).2.2.1

lemma n_lt_c {r : ℕ} (hr : r < G.rs) : G.n r < G.c := (G.n_le_d hr).trans_lt G.d_lt_c

/-- Whether row `r` has a copy head. -/
def isCopy (r : ℕ) : Bool :=
  match G.head r with
  | .copy _ _ => true
  | .recur _ _ _ => false

/-! ### Chain vectors -/

/-- `g_{r,i} = γ_r ρ^i φ_{r,i}`. -/
def gvec (r i : ℕ) : G.E := ((G.γ r * G.ρ ^ i : ℝ) : ℂ) • G.phi r i

/-- One row of chain vectors, given the previous row `prev`. -/
def rowVec (r : ℕ) (prev : ℕ → G.E) (i : ℕ) : G.E :=
  if r < G.rs ∧ i < G.c then
    match G.head r with
    | .copy U s => if i < G.d then (s : ℂ) • G.J r U ((G.t ^ i) G.e) else G.gvec r i
    | .recur m a Γ =>
        if i < m then (∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • prev (i + j)) + (Γ : ℂ) • G.phi r i
        else G.gvec r i
  else 0

/-- The chain vectors `h_{r,i}` (`0` outside `r < r_*`, `i < c`). -/
def chain : ℕ → ℕ → G.E
  | 0 => G.rowVec 0 0
  | r + 1 => G.rowVec (r + 1) (chain r)

lemma chain_eq (r : ℕ) : G.chain r = G.rowVec r (if r = 0 then 0 else G.chain (r - 1)) := by
  cases r <;> simp [chain]

lemma chain_of_not {r i : ℕ} (h : ¬ (r < G.rs ∧ i < G.c)) : G.chain r i = 0 := by
  rw [chain_eq]; simp [rowVec, h]

lemma chain_of_rs_le {r : ℕ} (i : ℕ) (h : G.rs ≤ r) : G.chain r i = 0 :=
  G.chain_of_not (by omega)

lemma chain_of_c_le (r : ℕ) {i : ℕ} (h : G.c ≤ i) : G.chain r i = 0 :=
  G.chain_of_not (by omega)

lemma chain_gap {r i : ℕ} (hr : r < G.rs) (hi : G.n r ≤ i) (hic : i < G.c) :
    G.chain r i = G.gvec r i := by
  rw [chain_eq]
  simp only [rowVec, hr, hic, and_self, ite_true]
  unfold n at hi
  split
  · next U s h => rw [h] at hi; simp [show ¬ i < G.d by simpa using hi]
  · next m a Γ h => rw [h] at hi; simp [show ¬ i < m by simpa using hi]

lemma chain_copy {r i : ℕ} (hr : r < G.rs) {U s} (h : G.head r = .copy U s) (hi : i < G.d) :
    G.chain r i = (s : ℂ) • G.J r U ((G.t ^ i) G.e) := by
  rw [chain_eq]
  simp [rowVec, hr, hi.trans G.d_lt_c, h, hi]

lemma chain_recur {r i : ℕ} (hr : r < G.rs) {m a Γ} (h : G.head r = .recur m a Γ) (hi : i < m) :
    G.chain r i =
      (∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (i + j)) + (Γ : ℂ) • G.phi r i := by
  have h1 := (G.recur_ok r hr m a Γ h)
  have hic : i < G.c := hi.trans_le (h1.2.2.1.trans G.d_lt_c.le)
  rw [chain_eq]
  simp [rowVec, hr, hic, h, hi, show r ≠ 0 by omega]

/-- `h_k`, `k = rc + i`. -/
def hk (k : ℕ) : G.E := G.chain (k / G.c) (k % G.c)

lemma hk_eq (r i : ℕ) (hi : i < G.c) : G.hk (r * G.c + i) = G.chain r i := by
  have hc := G.c_pos
  unfold hk
  rw [show r * G.c + i = i + G.c * r by ring, Nat.add_mul_div_left _ _ hc,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, zero_add]

/-! ### The chain basis -/

/-- The chain vectors as a family indexed by `Fin r_* × Fin c`. -/
def chainFam (a : Fin G.rs × Fin G.c) : G.E := G.chain a.1 a.2

lemma chain_mem_span (r i : ℕ) :
    G.chain r i ∈ Submodule.span ℂ (Set.range G.chainFam) := by
  by_cases h : r < G.rs ∧ i < G.c
  · exact Submodule.subset_span ⟨(⟨r, h.1⟩, ⟨i, h.2⟩), rfl⟩
  · rw [G.chain_of_not h]; exact Submodule.zero_mem _

lemma phi_mem_span {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) :
    G.phi r i ∈ Submodule.span ℂ (Set.range G.chainFam) := by
  set W := Submodule.span ℂ (Set.range G.chainFam)
  by_cases hg : G.n r ≤ i
  · -- gap: `φ = (γ ρ^i)⁻¹ h`
    have hγ : (G.γ r * G.ρ ^ i : ℝ) ≠ 0 :=
      (mul_pos (G.γ_pos r hr) (pow_pos (by linarith [G.one_lt_ρ]) _)).ne'
    have : G.phi r i = (((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹ • G.chain r i := by
      rw [G.chain_gap hr hg hi, gvec, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hγ), one_smul]
    rw [this]; exact W.smul_mem _ (G.chain_mem_span r i)
  · push Not at hg
    unfold n at hg
    split at hg
    · next U s hh =>
      -- copy head: `φ = J_r v`, `v = Σ ξ_k(v) t^k e`, `J_r t^k e = s⁻¹ h_{r,k}`
      obtain ⟨v, hv⟩ := G.phi_eq_J hg U
      rw [← hv, ← sum_xi G.isBlock v, map_sum]
      refine W.sum_mem fun k _ => ?_
      rw [map_smul]
      refine W.smul_mem _ ?_
      have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (G.copy_pos r hr U s hh).ne'
      have : G.J r U ((G.t ^ (k : ℕ)) G.e) = (s : ℂ)⁻¹ • G.chain r k := by
        rw [G.chain_copy hr hh k.2, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rw [this]; exact W.smul_mem _ (G.chain_mem_span r k)
    · next m a Γ hh =>
      -- recursion head: `Γ φ = h_{r,i} - Σ a_j h_{r-1,i+j}`
      have hΓ : (Γ : ℂ) ≠ 0 := by exact_mod_cast (G.recur_ok r hr m a Γ hh).2.2.2.2.ne'
      have hrec := G.chain_recur hr hh hg
      have : G.phi r i = (Γ : ℂ)⁻¹ • (G.chain r i -
          ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (i + j)) := by
        rw [hrec, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΓ, one_smul]
      rw [this]
      refine W.smul_mem _ (W.sub_mem (G.chain_mem_span r i) (W.sum_mem fun j _ => ?_))
      exact W.smul_mem _ (G.chain_mem_span _ _)

lemma span_chainFam : Submodule.span ℂ (Set.range G.chainFam) = ⊤ := by
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ).toBasis.span_eq,
    Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [← G.phi_fin a]
  exact G.phi_mem_span a.1.2 a.2.2

/-- **The chain basis** (BCNR §2.b): the chain vectors form a basis of `E`. -/
def chainBasis : Basis (Fin G.rs × Fin G.c) ℂ G.E :=
  basisOfTopLeSpanOfCardEqFinrank G.chainFam G.span_chainFam.ge
    (by rw [finrank_euclideanSpace])

@[simp] lemma chainBasis_apply (a : Fin G.rs × Fin G.c) : G.chainBasis a = G.chain a.1 a.2 := by
  simp [chainBasis, chainFam]

/-! ### The operator `S` -/

/-- The successor of `h_{r,i}` in lexicographic order. -/
def next (a : Fin G.rs × Fin G.c) : G.E :=
  if (a.2 : ℕ) + 1 < G.c then G.chain a.1 (a.2 + 1) else G.chain (a.1 + 1) 0

/-- `S h_k = h_{k+1}`. -/
def S : G.E →L[ℂ] G.E := LinearMap.toContinuousLinearMap (G.chainBasis.constr ℂ G.next)

lemma S_chain (r : ℕ) {i : ℕ} (hi : i < G.c) :
    G.S (G.chain r i) = if i + 1 < G.c then G.chain r (i + 1) else G.chain (r + 1) 0 := by
  by_cases hr : r < G.rs
  · have := G.chainBasis.constr_basis ℂ G.next (⟨r, hr⟩, ⟨i, hi⟩)
    simp only [chainBasis_apply] at this
    simp only [S, LinearMap.coe_toContinuousLinearMap', this, next]
  · rw [G.chain_of_rs_le i (by omega), map_zero, G.chain_of_rs_le _ (by omega),
      G.chain_of_rs_le _ (by omega)]
    simp

lemma S_chain_of_lt (r : ℕ) {i : ℕ} (hi : i + 1 < G.c) :
    G.S (G.chain r i) = G.chain r (i + 1) := by
  rw [G.S_chain r (by omega), if_pos hi]

lemma S_chain_last (r : ℕ) : G.S (G.chain r (G.c - 1)) = G.chain (r + 1) 0 := by
  have := G.c_pos
  rw [G.S_chain r (by omega), if_neg (by omega)]

lemma S_pow_chain_of_lt (r : ℕ) {i m : ℕ} (h : i + m < G.c) :
    (G.S ^ m) (G.chain r i) = G.chain r (i + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih (by omega), G.S_chain_of_lt r (by omega),
      add_assoc]

/-- BCNR (2.2): `S^c h_{r,i} = h_{r+1,i}`. -/
lemma S_pow_c_chain (r i : ℕ) : (G.S ^ G.c) (G.chain r i) = G.chain (r + 1) i := by
  by_cases hi : i < G.c
  · have hc : G.S ^ G.c = G.S ^ i * (G.S * G.S ^ (G.c - 1 - i)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hc, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      G.S_pow_chain_of_lt r (by omega), show i + (G.c - 1 - i) = G.c - 1 by omega,
      G.S_chain_last, G.S_pow_chain_of_lt (r + 1) (by omega), zero_add]
  · rw [G.chain_of_c_le r (by omega), G.chain_of_c_le _ (by omega), map_zero]

lemma S_pow_mul_c_chain (m r i : ℕ) : (G.S ^ (m * G.c)) (G.chain r i) = G.chain (r + m) i := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, pow_add, ContinuousLinearMap.mul_apply, G.S_pow_c_chain, ih,
      show r + 1 + m = r + (m + 1) by ring]

lemma S_pow_chain_zero (r i : ℕ) (hi : i < G.c) :
    (G.S ^ (r * G.c + i)) (G.chain 0 0) = G.chain r i := by
  rw [add_comm, pow_add, ContinuousLinearMap.mul_apply, G.S_pow_mul_c_chain, zero_add,
    G.S_pow_chain_of_lt r (by omega), zero_add]

/-- **`(E, S, h_{0,0})` is a block of dimension `r_* c`** (paper §4.1). -/
theorem isBlock_S : IsBlock G.S (G.chain 0 0) (G.rs * G.c) := by
  refine ⟨Nat.mul_pos (by have := G.one_le_rs; omega) G.c_pos,
    by rw [finrank_euclideanSpace]; simp, ?_, ?_⟩
  · apply ContinuousLinearMap.coe_injective
    refine G.chainBasis.ext fun a => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_zero, LinearMap.zero_apply,
      chainBasis_apply]
    rw [G.S_pow_mul_c_chain, G.chain_of_rs_le _ (by omega)]
  · rw [eq_top_iff, ← G.span_chainFam, Submodule.span_le]
    rintro _ ⟨⟨⟨r, hr⟩, ⟨i, hi⟩⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨r * G.c + i, ?_⟩, ?_⟩
    · calc r * G.c + i < r * G.c + G.c := by omega
        _ = (r + 1) * G.c := by ring
        _ ≤ G.rs * G.c := Nat.mul_le_mul_right _ hr
    · simp only [chainFam]; exact G.S_pow_chain_zero r i hi

/-! ### The comparison operator `D` -/

/-- The term `J_r A J_r^*` of a copy row (`0` for a recursion row). -/
def copyTerm (r : ℕ) (A : K →L[ℂ] K) : G.E →L[ℂ] G.E :=
  match G.head r with
  | .copy U _ => G.J r U ∘L A ∘L ContinuousLinearMap.adjoint (G.J r U)
  | .recur _ _ _ => 0

/-- `Σ_{copy heads} J_r A J_r^*`. -/
def copyPart (A : K →L[ℂ] K) : G.E →L[ℂ] G.E := ∑ r ∈ Finset.range G.rs, G.copyTerm r A

/-- The image of the coordinate `a` under the weighted truncated shift outside the copy heads:
weight `1` on a recursion head, `ρ` on a gap, `0` on a copy head and on the last coordinate of each
head and gap. -/
def dimg (a : Fin G.rs × Fin G.c) : G.E :=
  if (a.2 : ℕ) < G.n a.1 then
    (if G.isCopy a.1 then 0 else if (a.2 : ℕ) + 1 < G.n a.1 then G.phi a.1 (a.2 + 1) else 0)
  else (if (a.2 : ℕ) + 1 < G.c then (G.ρ : ℂ) • G.phi a.1 (a.2 + 1) else 0)

/-- The shift part `D_sh` of `D`. -/
def Dsh : G.E →L[ℂ] G.E :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ).toBasis.constr ℂ G.dimg)

/-- **The comparison operator** `D = Σ_{copy heads} J_r t J_r^* + D_sh` (BCNR §2.c). -/
def D : G.E →L[ℂ] G.E := G.copyPart G.t + G.Dsh

lemma Dsh_phi (a : Fin G.rs × Fin G.c) : G.Dsh (G.phi a.1 a.2) = G.dimg a := by
  have := (EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ).toBasis.constr_basis ℂ G.dimg a
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at this
  simp only [Dsh, LinearMap.coe_toContinuousLinearMap', G.phi_fin a, this]

end Grid

end InvSubset
