/-
InvSubset/IH/Tower/Embed.lean — the embeddings `ι_n : K_n → ℓ²`, for every tower.

Paper labels: `subsec:limit` (Section 3.3), `eq:tw-iota` (3.2), `def:tower` (Definition 3.3).

Paper (`sec_towers.tex`), Section 3.3:

  "Let (b_j)_{j≥1} be the standard orthonormal basis of ℓ², and let ι_0 be a unitary from K_0 onto
   span{b_1}. Given an isometry ι_n : K_n → ℓ² with range span{b_1,…,b_{d_n}}, define ι_{n+1} on V_nK_n by
   ι_{n+1}V_nv = ι_nv, and on K_{n+1} ⊖ V_nK_n, a space of dimension d_{n+1} − d_n, as any unitary onto
   span{b_{d_n+1},…,b_{d_{n+1}}}. […] This gives isometries ι_n : K_n → ℓ² with
     (3.2)  ι_{n+1}V_n = ι_n,  ι_mV_{m,n} = ι_n (n ≤ m),  ι_nK_n = span{b_1,…,b_{d_n}}.
   Since ι_m^*ι_m = I, it follows that ι_m^*ι_n = V_{m,n} for n ≤ m. Let P_n = ι_nι_n^* […]. The subspaces
   ι_nK_n increase with n and, by (H2), their union is the space of finitely supported sequences. Hence
   ⋃_n ι_nK_n is dense in ℓ², and P_n → I strongly."

Lean: orthonormal bases `b^n` of `K_n` indexed by `Fin d_n` are chosen recursively with
`V_n b^n_j = b^{n+1}_j` for `j < d_n` (Mathlib's extension of an orthonormal family to an orthonormal basis),
and `ι_n b^n_j = unitVec j` (DEVIATIONS IH2.2).
The statements after `exists_embedding` are about any isometries `ι_n` with (3.2) (`IsTowerEmbedding`).
-/
import InvSubset.IH.Tower.Basic

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

lemma orthonormal_unitVec : Orthonormal ℂ unitVec := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [unitVec, lp.inner_single_left]
  by_cases h : i = j
  · subst h; simp [unitVec]
  · simp [unitVec, h]

namespace HTower

variable (𝔗 : HTower)

/-- One step: an orthonormal basis of `K_n` extends, through `V_n`, to one of `K_{n+1}`. -/
lemma exists_basis_succ (n : ℕ) (b : OrthonormalBasis (Fin (𝔗.d n)) ℂ (𝔗.K n)) :
    ∃ b' : OrthonormalBasis (Fin (𝔗.d (n + 1))) ℂ (𝔗.K (n + 1)),
      ∀ j : Fin (𝔗.d n), b' (Fin.castLE (𝔗.H2_mono n) j) = 𝔗.V n (b j) := by
  classical
  let v : Fin (𝔗.d (n + 1)) → 𝔗.K (n + 1) := fun i =>
    if h : (i : ℕ) < 𝔗.d n then 𝔗.V n (b ⟨i, h⟩) else 0
  let s : Set (Fin (𝔗.d (n + 1))) := {i | (i : ℕ) < 𝔗.d n}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    have h1 := b.orthonormal.comp_linearIsometry (𝔗.V n)
    have h2 := h1.comp (fun i : s => (⟨((i : Fin (𝔗.d (n + 1))) : ℕ), i.2⟩ : Fin (𝔗.d n))) (fun i j hij => by
      have := congrArg Fin.val hij
      exact Subtype.ext (Fin.ext this))
    convert h2 using 1
    ext1 i
    have hi : ((i : Fin (𝔗.d (n + 1))) : ℕ) < 𝔗.d n := i.2
    simp [v, hi]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, 𝔗.finrank_K])
  refine ⟨b', fun j => ?_⟩
  rw [hb' _ (show Fin.castLE (𝔗.H2_mono n) j ∈ s from j.2)]
  simp [v]

/-- The compatible orthonormal bases. -/
def onb : ∀ n, OrthonormalBasis (Fin (𝔗.d n)) ℂ (𝔗.K n)
  | 0 => (stdOrthonormalBasis ℂ (𝔗.K 0)).reindex (finCongr (𝔗.finrank_K 0))
  | n + 1 => (𝔗.exists_basis_succ n (onb n)).choose

lemma V_onb (n : ℕ) (j : Fin (𝔗.d n)) :
    𝔗.V n (𝔗.onb n j) = 𝔗.onb (n + 1) (Fin.castLE (𝔗.H2_mono n) j) :=
  ((𝔗.exists_basis_succ n (𝔗.onb n)).choose_spec j).symm

/-- `ι_n` as a linear map: `ι_n b^n_j = unitVec j`. -/
def iotaLin (n : ℕ) : 𝔗.K n →ₗ[ℂ] L2 :=
  (𝔗.onb n).toBasis.constr ℂ fun j : Fin (𝔗.d n) => unitVec j

lemma iotaLin_onb (n : ℕ) (j : Fin (𝔗.d n)) : 𝔗.iotaLin n (𝔗.onb n j) = unitVec j := by
  have := (𝔗.onb n).toBasis.constr_basis ℂ (fun j : Fin (𝔗.d n) => unitVec j) j
  rwa [OrthonormalBasis.coe_toBasis] at this

/-- **Section 3.3**: the isometry `ι_n : K_n → ℓ²`. -/
def iota (n : ℕ) : 𝔗.K n →ₗᵢ[ℂ] L2 :=
  (𝔗.iotaLin n).isometryOfOrthonormal (v := (𝔗.onb n).toBasis)
    (by rw [OrthonormalBasis.coe_toBasis]; exact (𝔗.onb n).orthonormal)
    (by
      have h : (𝔗.iotaLin n) ∘ (𝔗.onb n).toBasis = fun j : Fin (𝔗.d n) => unitVec j := by
        ext1 j
        rw [Function.comp_apply, OrthonormalBasis.coe_toBasis, 𝔗.iotaLin_onb]
      rw [h]
      exact orthonormal_unitVec.comp _ Fin.val_injective)

lemma iota_onb (n : ℕ) (j : Fin (𝔗.d n)) : 𝔗.iota n (𝔗.onb n j) = unitVec j :=
  𝔗.iotaLin_onb n j

/-- **(3.2), existence**: the `ι_n` satisfy `ι_{n+1}V_n = ι_n` and
`ι_nK_n = span{b_1,…,b_{d_n}}`. -/
theorem isTowerEmbedding_iota : IsTowerEmbedding 𝔗 𝔗.iota := by
  refine ⟨fun n v => ?_, fun n => ?_⟩
  · have h : (𝔗.iota (n + 1)).toLinearMap ∘ₗ (𝔗.V n).toLinearMap = (𝔗.iota n).toLinearMap := by
      refine (𝔗.onb n).toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis]
      show 𝔗.iota (n + 1) (𝔗.V n (𝔗.onb n j)) = 𝔗.iota n (𝔗.onb n j)
      rw [𝔗.V_onb, 𝔗.iota_onb, 𝔗.iota_onb]
      rfl
    exact LinearMap.congr_fun h v
  · rw [LinearMap.range_eq_map, ← (𝔗.onb n).toBasis.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext1 j
    rw [Function.comp_apply, OrthonormalBasis.coe_toBasis]
    exact 𝔗.iota_onb n j

/-- Every tower has embeddings with (3.2). -/
theorem exists_embedding : ∃ ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2, IsTowerEmbedding 𝔗 ι :=
  ⟨𝔗.iota, 𝔗.isTowerEmbedding_iota⟩

end HTower

/-! ### Consequences of (3.2), for any embeddings -/

namespace IsTowerEmbedding

variable {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} (h : IsTowerEmbedding 𝔗 ι)

include h

/-- (3.2), second equation: `ι_mV_{m,n} = ι_n` for `n ≤ m`. -/
theorem iota_Vmn {n m : ℕ} (hnm : n ≤ m) (v : 𝔗.K n) : ι m (𝔗.Vmn hnm v) = ι n v := by
  induction m, hnm using Nat.le_induction with
  | base => rw [HTower.Vmn_self]
  | succ m hm ih => rw [HTower.Vmn_succ _ hm, h.1, ih]

/-- `ι_m^*ι_n = V_{m,n}` for `n ≤ m`. -/
theorem adjoint_iota {n m : ℕ} (hnm : n ≤ m) (v : 𝔗.K n) :
    ContinuousLinearMap.adjoint (ι m).toContinuousLinearMap (ι n v) = 𝔗.Vmn hnm v := by
  rw [← h.iota_Vmn hnm]
  exact DFunLike.congr_fun (ι m).adjoint_comp_self _

/-- "`⋃_n ι_nK_n` is dense in `ℓ²`". -/
theorem dense_iUnion : Dense (⋃ n, Set.range (ι n)) := by
  -- finitely supported sequences lie in the union
  have hmem : ∀ (x : L2) (N : ℕ), ∑ j ∈ Finset.range N, lp.single 2 j (x j) ∈
      ⋃ n, Set.range (ι n) := by
    intro x N
    obtain ⟨n, hn⟩ := (𝔗.H2_tendsto.eventually_ge_atTop N).exists
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have : ∑ j ∈ Finset.range N, lp.single 2 j (x j) ∈ LinearMap.range (ι n).toLinearMap := by
      rw [h.2 n]
      refine Submodule.sum_mem _ fun j hj => ?_
      have hj' : j < 𝔗.d n := (Finset.mem_range.1 hj).trans_le hn
      have : lp.single (E := fun _ : ℕ => ℂ) 2 j (x j) = x j • unitVec j := by
        rw [unitVec, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩)
    exact this
  intro x
  have hx : HasSum (fun j => lp.single 2 j (x j)) x := lp.hasSum_single (by norm_num) x
  exact mem_closure_of_tendsto hx.tendsto_sum_nat (Eventually.of_forall (hmem x))

end IsTowerEmbedding

end InvSubset
