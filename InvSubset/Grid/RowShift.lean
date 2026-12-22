/-
InvSubset/Grid/RowShift.lean — Lemma 4.1 (one step, one row) and the boundary sum (4.6), (4.7).

Paper labels: `lem:coordinates` (Lemma 4.1), `subsec:grids` (Section 4.1), `eq:step-gap` (4.2),
 `eq:step-copy` (4.3), `eq:step-rec` (4.4), `eq:onerow` (4.5), `eq:SD` (4.6), `eq:boundary` (4.7).

Paper (`inverse_hyp.tex`), Section 4.1:

  "Lemma 4.1 ([BCNR, Lemma 2.1]). (a) One step. In the gap of row r,
     S φ_{r,i} = ρ φ_{r,i+1} (n_r ≤ i < c−1),   S φ_{r,c−1} = h_{r+1,0} / (γ_r ρ^{c−1}).        (4.2)
   On a copy head,
     S J_r v = J_r t v + (ξ_{d−1}(v)/s_r) g_{r,d}   (v ∈ K).                                  (4.3)
   On a recursion head, S φ_{r,i} = φ_{r,i+1} for 0 ≤ i < n_r−1, and
     S φ_{r,n_r−1} = (1/Γ_r) (g_{r,n_r} − Σ_{j=0}^ℓ a_{r,j} h_{r−1,n_r+j}).                    (4.4)
   (b) One row. The row shift acts on the coordinates as follows:
     S^c φ_{r,i} = h_{r+1,i} / (γ_r ρ^i)   (gaps),      S^c J_r t^i e = h_{r+1,i} / s_r  (copy heads, i < d),
     S^c φ_{r,i} = (1/Γ_r) (h_{r+1,i} − Σ_{j=0}^ℓ a_{r,j} h_{r,i+j})   (recursion heads, i < n_r).   (4.5)"

  "‖S − D‖ ≤ Σ_∂                                                                             (4.6)
   [BCNR, (2.7)], where the boundary sum is [BCNR, (2.8)]
     Σ_∂ = Σ_{copy heads} ‖ξ_{d−1}‖ γ_r ρ^d / s_r
        + Σ_{recursion heads} (1/Γ_r) ‖g_{r,n_r} − Σ_{j=0}^ℓ a_{r,j} h_{r−1,n_r+j}‖
        + Σ_{r < r_*−1} ‖h_{r+1,0}‖ / (γ_r ρ^{c−1})."                                     (4.7)
  (The boundary sum `Σ_∂` is `Grid.bd`.)

As in the paper, `S − D` is written as an explicit sum of rank-one maps (`rankOne`), one per
exceptional coordinate or copy head, and the triangle inequality gives `‖S − D‖ ≤ bd`
(DEVIATIONS, Grids G5).
-/
import InvSubset.Grid.Basic

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable (G : Grid K)

/-! ### Orthogonality of coordinates and of the copy heads -/

lemma inner_phi_phi_of_ne {r i r' i' : ℕ} (h : r ≠ r' ∨ i ≠ i') :
    ⟪G.phi r i, G.phi r' i'⟫_ℂ = 0 := by
  by_cases h1 : r < G.rs ∧ i < G.c
  · by_cases h2 : r' < G.rs ∧ i' < G.c
    · rw [G.inner_phi_left h1.1 h1.2, G.phi_apply h2.1 h2.2]
      simp only
      rw [if_neg]; tauto
    · rw [G.phi_of_not h2, inner_zero_right]
  · rw [G.phi_of_not h1, inner_zero_left]

lemma inner_phi_self {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) : ⟪G.phi r i, G.phi r i⟫_ℂ = 1 := by
  rw [G.inner_phi_left hr hi, G.phi_apply hr hi]; simp

lemma inner_phi_place {r i r' : ℕ} (h : r ≠ r' ∨ G.d ≤ i) (y : EuclideanSpace ℂ (Fin G.d)) :
    ⟪G.phi r i, G.place r' y⟫_ℂ = 0 := by
  rw [place_apply, inner_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inner_smul_right, G.inner_phi_phi_of_ne, mul_zero]
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by have := k.2; omega)

lemma inner_place_place {r r' : ℕ} (h : r ≠ r') (y y' : EuclideanSpace ℂ (Fin G.d)) :
    ⟪G.place r y, G.place r' y'⟫_ℂ = 0 := by
  rw [place_apply, sum_inner]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inner_smul_left, G.inner_phi_place (Or.inl h), mul_zero]

lemma adjoint_J_eq_zero {r : ℕ} (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) {x : G.E}
    (hx : ∀ w, ⟪x, G.J r U w⟫_ℂ = 0) : ContinuousLinearMap.adjoint (G.J r U) x = 0 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hx]

lemma adjoint_J_phi {r i r' : ℕ} (h : r ≠ r' ∨ G.d ≤ i) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) :
    ContinuousLinearMap.adjoint (G.J r' U) (G.phi r i) = 0 :=
  G.adjoint_J_eq_zero U fun w => G.inner_phi_place h _

lemma adjoint_J_J_of_ne {r r' : ℕ} (h : r ≠ r') (U U' : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d))
    (v : K) : ContinuousLinearMap.adjoint (G.J r' U') (G.J r U v) = 0 :=
  G.adjoint_J_eq_zero U' fun w => G.inner_place_place h _ _

/-! ### The parts of `D` -/

lemma copyTerm_phi {r i r' : ℕ} (h : r ≠ r' ∨ G.d ≤ i) (A : K →L[ℂ] K) :
    G.copyTerm r' A (G.phi r i) = 0 := by
  unfold copyTerm
  split
  · next U s _ => simp [G.adjoint_J_phi h U]
  · simp

lemma copyPart_phi {r i : ℕ} (h : ¬ (G.isCopy r = true ∧ i < G.d)) (A : K →L[ℂ] K) :
    G.copyPart A (G.phi r i) = 0 := by
  rw [copyPart, ContinuousLinearMap.sum_apply]
  refine Finset.sum_eq_zero fun r' _ => ?_
  by_cases hr : r = r'
  · subst hr
    rcases hh : G.head r with ⟨U, s⟩ | ⟨m, a, Γ⟩
    · exact G.copyTerm_phi (Or.inr (by simp [isCopy, hh] at h; omega)) A
    · simp [copyTerm, hh]
  · exact G.copyTerm_phi (Or.inl hr) A

lemma copyPart_J {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (A : K →L[ℂ] K)
    (v : K) : G.copyPart A (G.J r U v) = G.J r U (A v) := by
  rw [copyPart, ContinuousLinearMap.sum_apply, Finset.sum_eq_single r]
  · simp [copyTerm, hh, G.adjoint_J_J hr]
  · intro r' _ hr'
    unfold copyTerm
    split
    · next U' s' _ => simp [G.adjoint_J_J_of_ne (Ne.symm hr') U U' v]
    · simp
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

lemma Dsh_phi' {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) :
    G.Dsh (G.phi r i) = G.dimg (⟨r, hr⟩, ⟨i, hi⟩) :=
  G.Dsh_phi (⟨r, hr⟩, ⟨i, hi⟩)

lemma Dsh_J {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (v : K) :
    G.Dsh (G.J r U v) = 0 := by
  rw [J_apply, place_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, G.Dsh_phi' hr (k.2.trans G.d_lt_c)]
  simp [dimg, G.n_copy hh, isCopy, hh]

/-- `D J_r = J_r t` on a copy head. -/
lemma D_J {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (v : K) :
    G.D (G.J r U v) = G.J r U (G.t v) := by
  simp [D, G.copyPart_J hr hh, G.Dsh_J hr hh]

/-- `D` on a gap: the truncated shift of weight `ρ`. -/
lemma D_phi_gap {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i < G.c) :
    G.D (G.phi r i) = if i + 1 < G.c then (G.ρ : ℂ) • G.phi r (i + 1) else 0 := by
  have hnc : ¬ (G.isCopy r = true ∧ i < G.d) := by
    rintro ⟨h1, h2⟩
    rcases hh : G.head r with ⟨U, s⟩ | ⟨m, a, Γ⟩
    · rw [G.n_copy hh] at hn; omega
    · simp [isCopy, hh] at h1
  simp only [D, ContinuousLinearMap.add_apply, G.copyPart_phi hnc, zero_add, G.Dsh_phi' hr hi,
    dimg]
  rw [if_neg (by simpa using hn)]

/-- `D` on a recursion head: the truncated shift of weight `1`. -/
lemma D_phi_recur {r i : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) (hi : i < m) :
    G.D (G.phi r i) = if i + 1 < m then G.phi r (i + 1) else 0 := by
  have hm := (G.recur_ok r hr m a Γ hh).2.2.1
  have hic : i < G.c := by have := G.d_lt_c; omega
  have hnc : ¬ (G.isCopy r = true ∧ i < G.d) := by simp [isCopy, hh]
  simp only [D, ContinuousLinearMap.add_apply, G.copyPart_phi hnc, zero_add, G.Dsh_phi' hr hic,
    dimg, G.n_recur hh]
  simp [hi, isCopy, hh]

/-! ### Coordinates in terms of chain vectors -/

lemma gscale_ne {r : ℕ} (hr : r < G.rs) (i : ℕ) : ((G.γ r * G.ρ ^ i : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < G.γ r * G.ρ ^ i :=
    mul_pos (G.γ_pos r hr) (pow_pos (by linarith [G.one_lt_ρ]) _)
  exact_mod_cast this.ne'

lemma phi_gap_eq {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i < G.c) :
    G.phi r i = (((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹ • G.chain r i := by
  rw [G.chain_gap hr hn hi, gvec, smul_smul, inv_mul_cancel₀ (G.gscale_ne hr i), one_smul]

lemma J_copy_eq {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) {i : ℕ} (hi : i < G.d) :
    G.J r U ((G.t ^ i) G.e) = (s : ℂ)⁻¹ • G.chain r i := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (G.copy_pos r hr U s hh).ne'
  rw [G.chain_copy hr hh hi, smul_smul, inv_mul_cancel₀ hs, one_smul]

lemma phi_recur_eq {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i < m) : G.phi r i = (Γ : ℂ)⁻¹ • (G.chain r i -
      ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (i + j)) := by
  have hΓ : (Γ : ℂ) ≠ 0 := by exact_mod_cast (G.recur_ok r hr m a Γ hh).2.2.2.2.ne'
  rw [G.chain_recur hr hh hi, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hΓ, one_smul]

/-! ### The row shift (4.5), Lemma 4.1(b) = BCNR Lemma 2.1(b) -/

/-- (4.5), gaps: `S^c φ_{r,i} = h_{r+1,i} / (γ_r ρ^i)`. -/
theorem rowShift_gap {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i < G.c) :
    (G.S ^ G.c) (G.phi r i) = (((G.γ r * G.ρ ^ i : ℝ) : ℂ))⁻¹ • G.chain (r + 1) i := by
  rw [G.phi_gap_eq hr hn hi, map_smul, S_pow_c_chain]

/-- (4.5), copy heads: `S^c J_r t^i e = h_{r+1,i} / s_r`. -/
theorem rowShift_copy {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) {i : ℕ}
    (hi : i < G.d) : (G.S ^ G.c) (G.J r U ((G.t ^ i) G.e)) = (s : ℂ)⁻¹ • G.chain (r + 1) i := by
  rw [G.J_copy_eq hr hh hi, map_smul, S_pow_c_chain]

/-- (4.5), recursion heads: `S^c φ_{r,i} = (h_{r+1,i} − Σ_j a_{r,j} h_{r,i+j}) / Γ_r`. -/
theorem rowShift_recur {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i < m) : (G.S ^ G.c) (G.phi r i) = (Γ : ℂ)⁻¹ • (G.chain (r + 1) i -
      ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain r (i + j)) := by
  have hr1 := (G.recur_ok r hr m a Γ hh).1
  rw [G.phi_recur_eq hr hh hi, map_smul, map_sub, map_sum, S_pow_c_chain]
  simp only [map_smul, S_pow_c_chain, Nat.sub_add_cancel hr1]

/-! ### One step (4.2)–(4.4), Lemma 4.1(a) = BCNR Lemma 2.1(a) -/

lemma S_phi_gap {r i : ℕ} (hr : r < G.rs) (hn : G.n r ≤ i) (hi : i + 1 < G.c) :
    G.S (G.phi r i) = (G.ρ : ℂ) • G.phi r (i + 1) := by
  rw [G.phi_gap_eq hr hn (by omega), map_smul, G.S_chain_of_lt r hi,
    G.chain_gap hr (by omega) hi, gvec, smul_smul]
  congr 1
  have hγ : (G.γ r : ℂ) ≠ 0 := by exact_mod_cast (G.γ_pos r hr).ne'
  have hρ : (G.ρ : ℂ) ≠ 0 := by exact_mod_cast (show (0:ℝ) < G.ρ by linarith [G.one_lt_ρ]).ne'
  rw [pow_succ]
  push_cast
  field_simp

lemma S_phi_gap_last {r : ℕ} (hr : r < G.rs) :
    G.S (G.phi r (G.c - 1)) = (((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ))⁻¹ • G.chain (r + 1) 0 := by
  have := G.n_lt_c hr
  rw [G.phi_gap_eq hr (by omega) (by omega), map_smul, G.S_chain_last]

lemma S_J_copy {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (v : K) :
    G.S (G.J r U v) = G.J r U (G.t v) +
      (xi G.isBlock ⟨G.d - 1, by have := G.d_pos; omega⟩ v / s) • G.gvec r G.d := by
  have hd := G.d_pos
  have hdc := G.d_lt_c
  have key : ∀ k : Fin G.d, (s : ℂ)⁻¹ • G.S (G.chain r k) = G.J r U ((G.t ^ ((k : ℕ) + 1)) G.e) +
      (if (k : ℕ) = G.d - 1 then (s : ℂ)⁻¹ • G.gvec r G.d else 0) := by
    intro k
    rw [G.S_chain_of_lt r (by omega)]
    by_cases hk : (k : ℕ) + 1 < G.d
    · rw [if_neg (by omega), add_zero, G.J_copy_eq hr hh hk]
    · have hk' : (k : ℕ) + 1 = G.d := by omega
      rw [if_pos (by omega), hk', G.chain_gap hr (by rw [G.n_copy hh]) hdc, G.isBlock.2.2.1]
      simp
  have hJv : G.J r U v = ∑ k : Fin G.d, xi G.isBlock k v • ((s : ℂ)⁻¹ • G.chain r k) := by
    conv_lhs => rw [← sum_xi G.isBlock v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, G.J_copy_eq hr hh k.2]
  have htv : G.J r U (G.t v) =
      ∑ k : Fin G.d, xi G.isBlock k v • G.J r U ((G.t ^ ((k : ℕ) + 1)) G.e) := by
    conv_lhs => rw [← sum_xi G.isBlock v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, pow_succ', ContinuousLinearMap.mul_apply]
  rw [hJv, map_sum, htv]
  simp only [map_smul, key, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨G.d - 1, by omega⟩ : Fin G.d)]
  · rw [if_pos rfl, smul_smul, div_eq_mul_inv]
  · intro k _ hk
    rw [if_neg (fun h => hk (Fin.ext h)), smul_zero]
  · simp

lemma S_phi_recur_aux {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i < m) : G.S (G.phi r i) = (Γ : ℂ)⁻¹ • (G.chain r (i + 1) -
      ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (i + 1 + j)) := by
  have hm := (G.recur_ok r hr m a Γ hh).2.2.1
  have hc := G.c_ge
  rw [G.phi_recur_eq hr hh hi, map_smul, map_sub, map_sum, G.S_chain_of_lt r (by omega)]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j ≤ G.ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_smul, G.S_chain_of_lt _ (by omega), show i + j + 1 = i + 1 + j by ring]

lemma S_phi_recur {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) {i : ℕ}
    (hi : i + 1 < m) : G.S (G.phi r i) = G.phi r (i + 1) := by
  rw [G.S_phi_recur_aux hr hh (by omega), G.phi_recur_eq hr hh hi]

lemma S_phi_recur_last {r : ℕ} (hr : r < G.rs) {m a Γ} (hh : G.head r = .recur m a Γ) :
    G.S (G.phi r (m - 1)) = (Γ : ℂ)⁻¹ • (G.gvec r m -
      ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (m + j)) := by
  have h := G.recur_ok r hr m a Γ hh
  rw [G.S_phi_recur_aux hr hh (by omega), Nat.sub_add_cancel h.2.1,
    G.chain_gap hr (by rw [G.n_recur hh]) (by have := G.d_lt_c; omega)]

/-! ### The boundary sum (4.7) -/

/-- `ξ_{d−1}`. -/
def xiLast : K →L[ℂ] ℂ := xi G.isBlock ⟨G.d - 1, by have := G.d_pos; omega⟩

/-- The vector `g_{r,n_r} − Σ_j a_{r,j} h_{r−1,n_r+j}` of a recursion head. -/
def recDefect (r m : ℕ) (a : ℂ[X]) : G.E :=
  G.gvec r m - ∑ j ∈ Finset.range (G.ℓ + 1), a.coeff j • G.chain (r - 1) (m + j)

/-- The contribution of row `r` to the boundary sum (4.7). -/
def bdRow (r : ℕ) : ℝ :=
  (match G.head r with
    | .copy _ s => ‖G.xiLast‖ * G.γ r * G.ρ ^ G.d / s
    | .recur m a Γ => ‖G.recDefect r m a‖ / Γ) +
  (if r + 1 < G.rs then ‖G.chain (r + 1) 0‖ / (G.γ r * G.ρ ^ (G.c - 1)) else 0)

/-- **The boundary sum** `bd` of (4.7) (BCNR (2.8); denoted `β` there). -/
def bd : ℝ := ∑ r ∈ Finset.range G.rs, G.bdRow r

/-- The rank-one maps of row `r` whose sum is `S − D` (BCNR §2.c). -/
def rankOne (r : ℕ) : G.E →L[ℂ] G.E :=
  (match G.head r with
    | .copy U s => (G.xiLast ∘L ContinuousLinearMap.adjoint (G.J r U)).smulRight
        ((((G.γ r * G.ρ ^ G.d / s : ℝ)) : ℂ) • G.phi r G.d)
    | .recur m a Γ => (innerSL ℂ (G.phi r (m - 1))).smulRight ((Γ : ℂ)⁻¹ • G.recDefect r m a)) +
  (if r + 1 < G.rs then (innerSL ℂ (G.phi r (G.c - 1))).smulRight
      ((((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ))⁻¹ • G.chain (r + 1) 0) else 0)

lemma norm_rankOne_le {r : ℕ} (hr : r < G.rs) : ‖G.rankOne r‖ ≤ G.bdRow r := by
  have hγ := G.γ_pos r hr
  have hρ : 0 < G.ρ := by linarith [G.one_lt_ρ]
  unfold rankOne bdRow
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split
    · next U s hh =>
      have hs := G.copy_pos r hr U s hh
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      have h1 : ‖G.xiLast ∘L ContinuousLinearMap.adjoint (G.J r U)‖ ≤ ‖G.xiLast‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact mul_le_of_le_one_right (norm_nonneg _) (G.opNorm_J_le hr U)
      have h2 : ‖(((G.γ r * G.ρ ^ G.d / s : ℝ)) : ℂ)‖ = G.γ r * G.ρ ^ G.d / s := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2]
      calc ‖G.xiLast ∘L ContinuousLinearMap.adjoint (G.J r U)‖ *
            (G.γ r * G.ρ ^ G.d / s * ‖G.phi r G.d‖)
          ≤ ‖G.xiLast‖ * (G.γ r * G.ρ ^ G.d / s * 1) := by
            gcongr
            exact G.norm_phi_le r G.d
        _ = ‖G.xiLast‖ * G.γ r * G.ρ ^ G.d / s := by ring
    · next m a Γ hh =>
      have hΓ := (G.recur_ok r hr m a Γ hh).2.2.2.2
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hΓ.le]
      calc ‖G.phi r (m - 1)‖ * (Γ⁻¹ * ‖G.recDefect r m a‖) ≤ 1 * (Γ⁻¹ * ‖G.recDefect r m a‖) := by
            gcongr; exact G.norm_phi_le _ _
        _ = ‖G.recDefect r m a‖ / Γ := by ring
  · split_ifs
    · rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖G.phi r (G.c - 1)‖ * ((G.γ r * G.ρ ^ (G.c - 1))⁻¹ * ‖G.chain (r + 1) 0‖)
          ≤ 1 * ((G.γ r * G.ρ ^ (G.c - 1))⁻¹ * ‖G.chain (r + 1) 0‖) := by
            gcongr; exact G.norm_phi_le _ _
        _ = _ := by ring
    · simp

/-- Rank-one maps of other rows vanish on the coordinates of row `r`. -/
lemma rankOne_phi_of_ne {r r' i : ℕ} (h : r ≠ r') : G.rankOne r' (G.phi r i) = 0 := by
  unfold rankOne
  rw [ContinuousLinearMap.add_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · split
    · next U s _ => simp [G.adjoint_J_phi (Or.inl h) U]
    · simp [G.inner_phi_phi_of_ne (Or.inl (Ne.symm h))]
  · split_ifs
    · simp [G.inner_phi_phi_of_ne (Or.inl (Ne.symm h))]
    · simp

lemma rankOne_J_of_ne {r r' : ℕ} (h : r ≠ r') (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v : K) :
    G.rankOne r' (G.J r U v) = 0 := by
  unfold rankOne
  rw [ContinuousLinearMap.add_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · split
    · next U' s _ => simp [G.adjoint_J_J_of_ne h U U' v]
    · simp [J_apply, G.inner_phi_place (Or.inl (Ne.symm h))]
  · split_ifs
    · simp [J_apply, G.inner_phi_place (Or.inl (Ne.symm h))]
    · simp

/-- The sum of the rank-one maps. -/
def rankOneSum : G.E →L[ℂ] G.E := ∑ r ∈ Finset.range G.rs, G.rankOne r

lemma rankOneSum_phi {r i : ℕ} (hr : r < G.rs) :
    G.rankOneSum (G.phi r i) = G.rankOne r (G.phi r i) := by
  rw [rankOneSum, ContinuousLinearMap.sum_apply, Finset.sum_eq_single r]
  · intro r' _ h; exact G.rankOne_phi_of_ne (Ne.symm h)
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

lemma rankOneSum_J {r : ℕ} (hr : r < G.rs) (U : K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin G.d)) (v : K) :
    G.rankOneSum (G.J r U v) = G.rankOne r (G.J r U v) := by
  rw [rankOneSum, ContinuousLinearMap.sum_apply, Finset.sum_eq_single r]
  · intro r' _ h; exact G.rankOne_J_of_ne (Ne.symm h) U v
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

/-- The gap part of `rankOne r` on `φ_{r,i}`. -/
lemma gapPart_phi {r i : ℕ} (hr : r < G.rs) (hi : i < G.c) :
    (if r + 1 < G.rs then (innerSL ℂ (G.phi r (G.c - 1))).smulRight
      ((((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ))⁻¹ • G.chain (r + 1) 0) else 0) (G.phi r i) =
    if i = G.c - 1 then (((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ))⁻¹ • G.chain (r + 1) 0 else 0 := by
  by_cases hi' : i = G.c - 1
  · subst hi'
    rw [if_pos rfl]
    by_cases h1 : r + 1 < G.rs
    · rw [if_pos h1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        G.inner_phi_self hr hi, one_smul]
    · rw [if_neg h1, G.chain_of_rs_le 0 (show G.rs ≤ r + 1 by omega)]
      simp
  · rw [if_neg hi']
    split_ifs
    · simp [G.inner_phi_phi_of_ne (Or.inr (Ne.symm hi'))]
    · simp

/-- `S − D` is the sum of the rank-one maps (BCNR §2.c). -/
theorem S_sub_D : G.S - G.D = G.rankOneSum := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ).toBasis.ext fun a => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  rw [← G.phi_fin a]
  obtain ⟨⟨r, hr⟩, ⟨i, hi⟩⟩ := a
  simp only
  rw [G.rankOneSum_phi hr, ContinuousLinearMap.sub_apply]
  rcases hh : G.head r with ⟨U, s⟩ | ⟨m, a, Γ⟩
  · by_cases hid : i < G.d
    · -- a copy-head coordinate: write it as `J_r v`
      obtain ⟨v, hv⟩ := G.phi_eq_J hid U
      rw [← hv, G.S_J_copy hr hh, G.D_J hr hh, add_sub_cancel_left]
      unfold rankOne
      rw [hh]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, G.adjoint_J_J hr]
      have hgap : (if r + 1 < G.rs then (innerSL ℂ (G.phi r (G.c - 1))).smulRight
          ((((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : ℂ))⁻¹ • G.chain (r + 1) 0) else 0) (G.J r U v) = 0 := by
        split_ifs
        · simp [J_apply, G.inner_phi_place (Or.inr (show G.d ≤ G.c - 1 by
            have := G.d_lt_c; omega))]
        · simp
      rw [hgap, add_zero, gvec, xiLast]
      simp only [smul_smul]
      congr 1
      push_cast
      ring
    · -- a gap coordinate of a copy row
      have hn : G.n r ≤ i := by rw [G.n_copy hh]; omega
      unfold rankOne
      rw [hh]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, G.adjoint_J_phi (Or.inr (by omega : G.d ≤ i)) U, map_zero,
        zero_smul, zero_add]
      rw [G.gapPart_phi hr hi, G.D_phi_gap hr hn hi]
      by_cases hc : i + 1 < G.c
      · rw [if_pos hc, if_neg (show ¬ i = G.c - 1 by omega), G.S_phi_gap hr hn hc, sub_self]
      · have hi' : i = G.c - 1 := by omega
        rw [if_neg hc, if_pos hi', sub_zero]
        subst hi'
        exact G.S_phi_gap_last hr
  · have h := G.recur_ok r hr m a Γ hh
    have hdc := G.d_lt_c
    unfold rankOne
    rw [hh]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    rw [G.gapPart_phi hr hi]
    by_cases him : i < m
    · rw [G.D_phi_recur hr hh him, if_neg (show ¬ i = G.c - 1 by omega), add_zero]
      by_cases him1 : i + 1 < m
      · rw [if_pos him1, G.S_phi_recur hr hh him1, sub_self,
          G.inner_phi_phi_of_ne (Or.inr (by omega)), zero_smul]
      · have hi' : i = m - 1 := by omega
        subst hi'
        rw [if_neg him1, sub_zero, G.inner_phi_self hr hi, one_smul, G.S_phi_recur_last hr hh]
        rfl
    · have hn : G.n r ≤ i := by rw [G.n_recur hh]; omega
      rw [G.inner_phi_phi_of_ne (Or.inr (by omega)), zero_smul, zero_add, G.D_phi_gap hr hn hi]
      by_cases hc : i + 1 < G.c
      · rw [if_pos hc, if_neg (show ¬ i = G.c - 1 by omega), G.S_phi_gap hr hn hc, sub_self]
      · have hi' : i = G.c - 1 := by omega
        rw [if_neg hc, if_pos hi', sub_zero]
        subst hi'
        exact G.S_phi_gap_last hr

/-- **(4.6)** (BCNR (2.7)): `‖S − D‖ ≤ bd`. -/
theorem norm_S_sub_D_le : ‖G.S - G.D‖ ≤ G.bd := by
  rw [S_sub_D, rankOneSum, bd]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  exact G.norm_rankOne_le (Finset.mem_range.mp hr)

end Grid

end InvSubset
