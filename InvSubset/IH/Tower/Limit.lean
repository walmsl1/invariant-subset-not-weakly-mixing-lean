/-
InvSubset/IH/Tower/Limit.lean — Theorem 3.5(a), the limit operator of a tower.

Paper labels: `thm:towers` (Theorem 3.5(a)), `eq:tw-transfer` (3.3), `eq:tw-norm` (3.4),
`eq:tw-levelnorm` (3.7), `eq:tw-polylimit` (3.8), `eq:tw-finite` (3.9), `eq:tw-finitenorm` (3.10),
`eq:tw-iota` (3.2), `def:tower` (Definition 3.3), `prop:cyclic` (Proposition 3.7).

Paper (`sec_towers.tex`), Theorem 3.5(a):

  "For every tower the following hold. (a) The operators ι_nT_nι_n^* converge in the strong-* topology to
   an operator T on ℓ², the limit operator of the tower, and ‖T‖ ≤ sup_n‖T_n‖ ≤ 1 + τ_0 + η̃_0. For every n
   and every polynomial p of degree at most d_n,
     (3.3)  max{‖p(T)ι_n − ι_np(T_n)‖, ‖p(T)^*ι_n − ι_np(T_n)^*‖} ≤ η̃_n|p|₁,
     (3.4)  ‖p(T)‖ ≤ max{‖p(T_n)‖, (1+τ_n)|p|₁} + η̃_n|p|₁."

  and from its proof, which "uses (H1) and (H2)":
     (3.7)   ‖T_n‖ ≤ 1 + τ_0 + Σ_{j=1}^n η_j ≤ 1 + τ_0 + η̃_0  (n ≥ 0),
     (3.8)   ι_mp(T_m)ι_m^* → p(T) and ι_mp(T_m)^*ι_m^* → p(T)^* strongly as m → ∞,
     (3.9)   max{‖p(T_m)V_{m,n} − V_{m,n}p(T_n)‖, ‖p(T_m)^*V_{m,n} − V_{m,n}p(T_n)^*‖} ≤ (η̃_n − η̃_m)|p|₁,
     (3.10)  ‖p(T_m)‖ ≤ max{‖p(T_n)‖, (1+τ_n)|p|₁} + (η̃_n − η̃_m)|p|₁  (m ≥ n).

Lean: `HTower.limit_operator` is Theorem 3.5(a) in one statement. "The limit operator" is a predicate,
`IsLimitOp 𝔗 ι T`: strong convergence `ι_nT_nι_n^* → T`. The same condition is written out in
`TowerCyclicity`, the statement of Theorem 3.5(b), which is defined here and proved in `IH/Cyclic/Cyclic.lean`.
`exists_isLimitOp` gives existence, `IsLimitOp.unique` uniqueness, and every other clause
is proved for any `T` with `IsLimitOp 𝔗 ι T`, for any embeddings `ι` with (3.2).

The proof is the paper's. The arguments that the paper gives for `T_n` and repeats for `T_n^*` are stated once
for a family of operators `A_n` on `K_n` that satisfies `‖A_{n+1}V_n − V_nA_n‖ ≤ η_{n+1}L`
(DEVIATIONS IH2.3).
-/
import InvSubset.IH.Tower.Embed

open Polynomial Filter Topology Module ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Strong limits of bounded sequences of operators -/

section Strong

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If `‖A_n‖ ≤ C`, `A_n y → z` and `y_n → y`, then `A_n y_n → z`. -/
theorem tendsto_apply_of_bounded {A : ℕ → H →L[ℂ] H} {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C) {y z : H}
    (hA : Tendsto (fun n => A n y) atTop (𝓝 z)) {u : ℕ → H} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => A n (u n)) atTop (𝓝 z) := by
  have h0 : Tendsto (fun n => A n (u n - y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * ‖u n - y‖) (fun n => (A n).le_of_opNorm_le (hC n) _) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul C
    rwa [mul_zero] at this
  have := h0.add hA
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [← map_add, sub_add_cancel]

/-- "Products of uniformly bounded, strongly convergent sequences of operators converge strongly to the
product of the limits", for powers. -/
theorem tendsto_pow_apply_of_bounded {A : ℕ → H →L[ℂ] H} {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C)
    {S : H →L[ℂ] H} (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (S x))) (k : ℕ) (x : H) :
    Tendsto (fun n => (A n ^ k) x) atTop (𝓝 ((S ^ k) x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ']
    exact tendsto_apply_of_bounded hC (hA _) ih

variable [CompleteSpace H]

/-- A bounded sequence of operators which is pointwise Cauchy on a dense set converges strongly. -/
theorem exists_strong_limit {A : ℕ → H →L[ℂ] H} {C : ℝ} (hC : ∀ n, ‖A n‖ ≤ C) {D : Set H}
    (hD : Dense D) (hA : ∀ x ∈ D, CauchySeq fun n => A n x) :
    ∃ S : H →L[ℂ] H, ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (S x)) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hcau : ∀ x, CauchySeq fun n => A n x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hD x) (ε / (3 * (C + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hA y hy) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : ∀ n, dist (A n x) (A n y) < ε / 3 := by
      intro n
      calc dist (A n x) (A n y) = ‖A n (x - y)‖ := by rw [dist_eq_norm, map_sub]
        _ ≤ C * ‖x - y‖ := (A n).le_of_opNorm_le (hC n) _
        _ ≤ (C + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
        _ < (C + 1) * (ε / (3 * (C + 1))) := by
            rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hxy (by positivity)
        _ = ε / 3 := by field_simp
    calc dist (A n x) (A N x) ≤ dist (A n x) (A n y) + dist (A n y) (A N y) + dist (A N y) (A N x) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have := h1 N
          rw [dist_comm] at this
          exact add_lt_add (add_lt_add (h1 n) (hN n hn)) this
      _ = ε := by ring
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hcau x)
  exact ⟨continuousLinearMapOfTendsto A (tendsto_pi_nhds.2 hf), hf⟩

end Strong

/-! ### Families of operators along the tower -/

section Family

variable {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2}

/-- `ι_nAι_n^*`, for an operator `A` on `K_n`. -/
def lift (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) (n : ℕ) (A : 𝔗.K n →L[ℂ] 𝔗.K n) : L2 →L[ℂ] L2 :=
  (ι n).toContinuousLinearMap ∘L A ∘L adjoint (ι n).toContinuousLinearMap

lemma lift_apply (n : ℕ) (A : 𝔗.K n →L[ℂ] 𝔗.K n) (x : L2) :
    lift ι n A x = ι n (A (adjoint (ι n).toContinuousLinearMap x)) := rfl

lemma norm_adjoint_iota_apply_le (n : ℕ) (x : L2) :
    ‖adjoint (ι n).toContinuousLinearMap x‖ ≤ ‖x‖ := by
  have h : ‖adjoint (ι n).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact (ι n).norm_toContinuousLinearMap_le
  simpa using (adjoint (ι n).toContinuousLinearMap).le_of_opNorm_le h x

lemma norm_lift_le (n : ℕ) (A : 𝔗.K n →L[ℂ] 𝔗.K n) : ‖lift ι n A‖ ≤ ‖A‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [lift_apply, LinearIsometry.norm_map]
  exact (A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_adjoint_iota_apply_le n x) (norm_nonneg _))

lemma adjoint_lift (n : ℕ) (A : 𝔗.K n →L[ℂ] 𝔗.K n) :
    adjoint (lift ι n A) = lift ι n (adjoint A) := by
  rw [lift, lift, adjoint_comp, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- `(ι_nAι_n^*)^{k+1} = ι_nA^{k+1}ι_n^*`, "because `ι_n^*ι_n = I`". -/
lemma lift_pow_succ (n : ℕ) (A : 𝔗.K n →L[ℂ] 𝔗.K n) (k : ℕ) :
    lift ι n A ^ (k + 1) = lift ι n (A ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, pow_succ' A (k + 1)]
    ext1 x
    show lift ι n A (lift ι n (A ^ (k + 1)) x) = _
    have h : ∀ v, adjoint (ι n).toContinuousLinearMap (ι n v) = v :=
      fun v => DFunLike.congr_fun (ι n).adjoint_comp_self v
    rw [lift_apply, lift_apply, lift_apply, h]
    rfl

/-- The one-step estimates `‖A_{j+1}V_j − V_jA_j‖ ≤ η_{j+1}L` for `j ≥ n` give
`‖A_mV_{m,n} − V_{m,n}A_n‖ ≤ (η̃_n − η̃_m)L` for `m ≥ n`; this is the telescoping sum in the proof of
(3.9). -/
theorem norm_Vmn_sub_le {A : ∀ n, 𝔗.K n →L[ℂ] 𝔗.K n} {L : ℝ} {n : ℕ}
    (hA : ∀ j, n ≤ j → ‖A (j + 1) ∘L (𝔗.V j).toContinuousLinearMap -
      (𝔗.V j).toContinuousLinearMap ∘L A j‖ ≤ 𝔗.η (j + 1) * L) {m : ℕ} (hnm : n ≤ m) :
    ‖A m ∘L (𝔗.Vmn hnm).toContinuousLinearMap - (𝔗.Vmn hnm).toContinuousLinearMap ∘L A n‖ ≤
      (𝔗.etaTail n - 𝔗.etaTail m) * L := by
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hA n le_rfl)) (𝔗.η_pos n)
  have h0 : ∀ {m : ℕ}, n ≤ m → 0 ≤ (𝔗.etaTail n - 𝔗.etaTail m) * L := fun h =>
    mul_nonneg (sub_nonneg.2 (𝔗.etaTail_anti h)) hL
  refine opNorm_le_bound _ (h0 hnm) fun v => ?_
  show ‖A m (𝔗.Vmn hnm v) - 𝔗.Vmn hnm (A n v)‖ ≤ _
  induction m, hnm using Nat.le_induction with
  | base => rw [HTower.Vmn_self, HTower.Vmn_self]; simp
  | succ m hm ih =>
    rw [HTower.Vmn_succ _ hm, HTower.Vmn_succ _ hm]
    have h1 : ‖A (m + 1) (𝔗.V m (𝔗.Vmn hm v)) - 𝔗.V m (A m (𝔗.Vmn hm v))‖ ≤
        𝔗.η (m + 1) * L * ‖v‖ := by
      have := le_of_opNorm_le _ (hA m hm) (𝔗.Vmn hm v)
      rwa [LinearIsometry.norm_map] at this
    have h2 : ‖𝔗.V m (A m (𝔗.Vmn hm v)) - 𝔗.V m (𝔗.Vmn hm (A n v))‖ ≤
        (𝔗.etaTail n - 𝔗.etaTail m) * L * ‖v‖ := by
      rw [← map_sub, LinearIsometry.norm_map]; exact ih
    refine (norm_sub_le_norm_sub_add_norm_sub _ (𝔗.V m (A m (𝔗.Vmn hm v))) _).trans
      ((add_le_add h1 h2).trans_eq ?_)
    rw [𝔗.etaTail_eq m]; ring

/-- The strong limit of `ι_mA_mι_m^*` agrees with `A_n` on `K_n` up to `η̃_nL`; this is the passage from
(3.9) to (3.3). -/
theorem norm_limit_comp_iota_sub_le (hι : IsTowerEmbedding 𝔗 ι) {A : ∀ n, 𝔗.K n →L[ℂ] 𝔗.K n}
    {L : ℝ} {n : ℕ} (hA : ∀ j, n ≤ j → ‖A (j + 1) ∘L (𝔗.V j).toContinuousLinearMap -
      (𝔗.V j).toContinuousLinearMap ∘L A j‖ ≤ 𝔗.η (j + 1) * L)
    {S : L2 →L[ℂ] L2} (hS : ∀ x, Tendsto (fun m => lift ι m (A m) x) atTop (𝓝 (S x))) :
    ‖S ∘L (ι n).toContinuousLinearMap - (ι n).toContinuousLinearMap ∘L A n‖ ≤
      𝔗.etaTail n * L := by
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hA n le_rfl)) (𝔗.η_pos n)
  refine opNorm_le_bound _ (mul_nonneg (𝔗.etaTail_nonneg n) hL) fun v => ?_
  show ‖S (ι n v) - ι n (A n v)‖ ≤ _
  refine le_of_tendsto ((hS (ι n v)).sub_const (ι n (A n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [lift_apply, hι.adjoint_iota hm, ← hι.iota_Vmn hm (A n v), ← map_sub, LinearIsometry.norm_map]
  refine (le_of_opNorm_le _ (norm_Vmn_sub_le hA hm) v).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (norm_nonneg _)
  linarith [𝔗.etaTail_nonneg m]

/-- Bounded operators `A_n` on `K_n` with `‖A_{n+1}V_n − V_nA_n‖ ≤ η_{n+1}L`: the operators `ι_nA_nι_n^*`
converge strongly. -/
theorem exists_strong_limit_lift (hι : IsTowerEmbedding 𝔗 ι) {A : ∀ n, 𝔗.K n →L[ℂ] 𝔗.K n}
    {C L : ℝ} (hC : ∀ n, ‖A n‖ ≤ C)
    (hA : ∀ n, ‖A (n + 1) ∘L (𝔗.V n).toContinuousLinearMap -
      (𝔗.V n).toContinuousLinearMap ∘L A n‖ ≤ 𝔗.η (n + 1) * L) :
    ∃ S : L2 →L[ℂ] L2, ∀ x, Tendsto (fun n => lift ι n (A n) x) atTop (𝓝 (S x)) := by
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hA 0)) (𝔗.η_pos 0)
  refine exists_strong_limit (fun n => (norm_lift_le n (A n)).trans (hC n)) hι.dense_iUnion ?_
  intro x hx
  obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.1 hx
  rw [← cauchySeq_shift n]
  refine cauchySeq_of_le_geometric (1 / 2) (L * ‖v‖) (by norm_num) fun k => ?_
  have hm : n ≤ k + n := Nat.le_add_left _ _
  rw [show k + 1 + n = (k + n) + 1 by ring, dist_comm, dist_eq_norm, lift_apply, lift_apply,
    hι.adjoint_iota hm, hι.adjoint_iota (Nat.le_succ_of_le hm), HTower.Vmn_succ, ← hι.1 (k + n),
    ← map_sub, LinearIsometry.norm_map]
  have h1 := le_of_opNorm_le _ (hA (k + n)) (𝔗.Vmn hm v)
  rw [LinearIsometry.norm_map] at h1
  refine h1.trans ?_
  have h2 : 𝔗.η (k + n + 1) ≤ (1 / 2 : ℝ) ^ k :=
    (𝔗.η_le _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  calc 𝔗.η (k + n + 1) * L * ‖v‖ ≤ (1 / 2 : ℝ) ^ k * L * ‖v‖ := by gcongr
    _ = L * ‖v‖ * (1 / 2) ^ k := by ring

/-- "`P_n → I` strongly", where `P_n = ι_nι_n^*`. -/
theorem tendsto_lift_one (hι : IsTowerEmbedding 𝔗 ι) (x : L2) :
    Tendsto (fun n => lift ι n 1 x) atTop (𝓝 x) := by
  obtain ⟨S, hS⟩ := exists_strong_limit_lift hι (A := fun _ => 1) (C := 1) (L := 0)
    (fun _ => norm_id_le) (fun n => by
      rw [mul_zero]
      refine le_of_eq (norm_eq_zero.2 (sub_eq_zero.2 ?_))
      ext1 v; rfl)
  have hSx : ⇑S = id := by
    refine Continuous.ext_on hι.dense_iUnion S.continuous continuous_id fun y hy => ?_
    obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.1 hy
    have h0 := norm_limit_comp_iota_sub_le hι (A := fun _ => 1) (L := 0) (n := n)
      (fun j _ => by
        rw [mul_zero]
        refine le_of_eq (norm_eq_zero.2 (sub_eq_zero.2 ?_))
        ext1 v; rfl) hS
    rw [mul_zero] at h0
    exact DFunLike.congr_fun (sub_eq_zero.1 (norm_le_zero_iff.1 h0)) v
  have := hS x
  rwa [hSx] at this

/-- The first half of (3.8), for a family `A_n` on `K_n`: if `ι_mA_mι_m^* → S` strongly and
`sup‖A_m‖ < ∞`, then `ι_mp(A_m)ι_m^* → p(S)` strongly for every polynomial `p`. -/
theorem tendsto_lift_aeval (hι : IsTowerEmbedding 𝔗 ι) {A : ∀ n, 𝔗.K n →L[ℂ] 𝔗.K n} {C : ℝ}
    (hC : ∀ n, ‖A n‖ ≤ C) {S : L2 →L[ℂ] L2}
    (hS : ∀ x, Tendsto (fun m => lift ι m (A m) x) atTop (𝓝 (S x))) (p : ℂ[X]) (x : L2) :
    Tendsto (fun m => lift ι m (aeval (A m) p) x) atTop (𝓝 (aeval S p x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have := hp.add hq
    simp only [lift_apply, map_add, add_apply] at this ⊢
    exact this
  | monomial k a =>
    have hk : Tendsto (fun m => lift ι m (A m ^ k) x) atTop (𝓝 ((S ^ k) x)) := by
      rcases k with _ | k
      · simpa using tendsto_lift_one hι x
      · have := tendsto_pow_apply_of_bounded (fun n => (norm_lift_le n (A n)).trans (hC n)) hS
          (k + 1) x
        simpa only [lift_pow_succ] using this
    have := hk.const_smul a
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, lift_apply, smul_apply,
      map_smul] at this ⊢
    exact this

end Family

/-! ### The limit operator -/

/-- **"The limit operator of the tower"**: `T` is the strong limit of the operators `ι_nT_nι_n^*`. This is
the condition on `T` in `TowerCyclicity`. -/
def IsLimitOp (𝔗 : HTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) (T : L2 →L[ℂ] L2) : Prop :=
  ∀ x : L2, Tendsto
    (fun n => ι n (𝔗.T n (adjoint (ι n).toContinuousLinearMap x))) atTop (𝓝 (T x))

/-- **Theorem 3.5(b)**, "every nonzero vector of `ℓ²` is cyclic for `T`", where `T` is the limit operator
of a tower. The paper proves it as Proposition 3.7, following Badea, Calderaro, Noor and Reis,
arXiv:2612.17942v1, Proposition 5.5. In Lean it is the theorem `towerCyclicity`
(`InvSubset/IH/Cyclic/Cyclic.lean`).

The limit operator is given here as any `T ∈ B(ℓ²)` with `ι_n T_n ι_n* → T` strongly. Such a `T` is
unique; that it exists is Theorem 3.5(a), which is not part of this statement. Cyclicity for `T*`, the
other half of Proposition 3.7, is not part of it either. -/
def TowerCyclicity : Prop :=
  ∀ (𝔗 : HTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2), IsTowerEmbedding 𝔗 ι → ∀ T : L2 →L[ℂ] L2,
    (∀ x : L2, Tendsto
        (fun n => ι n (𝔗.T n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
        atTop (𝓝 (T x))) →
    ∀ x : L2, x ≠ 0 → IsCyclic T x

namespace HTower

variable (𝔗 : HTower)

/-- (3.7): `‖T_n‖ ≤ 1 + τ_0 + Σ_{j=1}^n η_j`. -/
theorem norm_T_le (n : ℕ) : ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + ∑ j ∈ Finset.range n, 𝔗.η (j + 1) := by
  have hl : l1 (X : ℂ[X]) = 1 := by simpa using Grid.l1_X_pow 1
  induction n with
  | zero => rw [𝔗.T_zero, norm_zero]; simpa using by linarith [𝔗.τ_pos 0]
  | succ n ih =>
    have h := 𝔗.H1_norm n X (natDegree_X_le.trans (𝔗.one_le_d n))
    rw [aeval_X, aeval_X, hl, mul_one, mul_one] at h
    have hs : 0 ≤ ∑ j ∈ Finset.range n, 𝔗.η (j + 1) :=
      Finset.sum_nonneg fun j _ => (𝔗.η_pos j).le
    rw [Finset.sum_range_succ]
    have := max_le ih (show 1 + 𝔗.τ n ≤ 1 + 𝔗.τ 0 + ∑ j ∈ Finset.range n, 𝔗.η (j + 1) by
      linarith [𝔗.τ_le_of_le (Nat.zero_le n)])
    linarith

/-- (3.7): `‖T_n‖ ≤ 1 + τ_0 + η̃_0`. -/
theorem norm_T_le' (n : ℕ) : ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.etaTail 0 := by
  refine (𝔗.norm_T_le n).trans ?_
  rw [𝔗.sum_η_eq n]
  linarith [𝔗.etaTail_nonneg n]

theorem bddAbove_norm_T : BddAbove (Set.range fun n => ‖𝔗.T n‖) :=
  ⟨_, Set.forall_mem_range.2 𝔗.norm_T_le'⟩

/-- `sup_n‖T_n‖ ≤ 1 + τ_0 + η̃_0`. -/
theorem iSup_norm_T_le : ⨆ n, ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.etaTail 0 := ciSup_le 𝔗.norm_T_le'

/-- (3.9), first norm. -/
theorem norm_aeval_Vmn_sub_le {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]} (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T m) p ∘L (𝔗.Vmn hnm).toContinuousLinearMap -
        (𝔗.Vmn hnm).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤
      (𝔗.etaTail n - 𝔗.etaTail m) * l1 p :=
  norm_Vmn_sub_le (A := fun j => aeval (𝔗.T j) p)
    (fun j hj => 𝔗.H1_fwd j p (hp.trans (𝔗.d_le_of_le hj))) hnm

/-- (3.9), second norm. -/
theorem norm_adjoint_aeval_Vmn_sub_le {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]}
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖adjoint (aeval (𝔗.T m) p) ∘L (𝔗.Vmn hnm).toContinuousLinearMap -
        (𝔗.Vmn hnm).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤
      (𝔗.etaTail n - 𝔗.etaTail m) * l1 p :=
  norm_Vmn_sub_le (A := fun j => adjoint (aeval (𝔗.T j) p))
    (fun j hj => 𝔗.H1_adj j p (hp.trans (𝔗.d_le_of_le hj))) hnm

/-- (3.10). -/
theorem norm_aeval_T_le {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]} (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval (𝔗.T m) p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) +
      (𝔗.etaTail n - 𝔗.etaTail m) * l1 p := by
  have hl := Grid.l1_nonneg p
  induction m, hnm using Nat.le_induction with
  | base => rw [sub_self, zero_mul, add_zero]; exact le_max_left _ _
  | succ m hm ih =>
    refine (𝔗.H1_norm m p (hp.trans (𝔗.d_le_of_le hm))).trans ?_
    have h1 : (1 + 𝔗.τ m) * l1 p ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) +
        (𝔗.etaTail n - 𝔗.etaTail m) * l1 p := by
      have h2 : (1 + 𝔗.τ m) * l1 p ≤ (1 + 𝔗.τ n) * l1 p :=
        mul_le_mul_of_nonneg_right (by linarith [𝔗.τ_le_of_le hm]) hl
      have h3 := mul_nonneg (sub_nonneg.2 (𝔗.etaTail_anti hm)) hl
      linarith [le_max_right ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p)]
    refine (add_le_add_left (max_le ih h1) _).trans_eq ?_
    rw [𝔗.etaTail_eq m]; ring

variable {𝔗} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2}

/-- Theorem 3.5(a), existence of the limit operator. -/
theorem exists_isLimitOp (hι : IsTowerEmbedding 𝔗 ι) : ∃ T : L2 →L[ℂ] L2, IsLimitOp 𝔗 ι T :=
  exists_strong_limit_lift hι (A := 𝔗.T) (L := l1 (X : ℂ[X])) 𝔗.norm_T_le' fun n => by
    simpa using 𝔗.H1_fwd n X (natDegree_X_le.trans (𝔗.one_le_d n))

end HTower

namespace IsLimitOp

variable {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- The limit operator is unique. -/
theorem unique {T' : L2 →L[ℂ] L2} (hT : IsLimitOp 𝔗 ι T) (hT' : IsLimitOp 𝔗 ι T') : T = T' :=
  ContinuousLinearMap.ext fun x => tendsto_nhds_unique (hT x) (hT' x)

/-- Theorem 3.5(a): the convergence is strong-*, that is, also `ι_nT_n^*ι_n^* → T^*` strongly. -/
theorem adjoint (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) (x : L2) :
    Tendsto (fun n => ι n (ContinuousLinearMap.adjoint (𝔗.T n)
      (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x))) atTop
      (𝓝 (ContinuousLinearMap.adjoint T x)) := by
  obtain ⟨T', hT'⟩ := exists_strong_limit_lift hι
    (A := fun n => ContinuousLinearMap.adjoint (𝔗.T n)) (L := l1 (X : ℂ[X]))
    (fun n => by rw [LinearIsometryEquiv.norm_map]; exact 𝔗.norm_T_le' n) fun n => by
      simpa using 𝔗.H1_adj n X (natDegree_X_le.trans (𝔗.one_le_d n))
  -- "Letting m → ∞ in ⟨T̃_mx, y⟩ = ⟨x, T̃_m^*y⟩ shows that T' = T^*"
  have h : T' = ContinuousLinearMap.adjoint T := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro y z
    refine tendsto_nhds_unique ((hT' y).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (hT z)).congr fun n => ?_)
    show ⟪y, lift ι n (𝔗.T n) z⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_lift]
  rw [← h]
  exact hT' x

/-- Theorem 3.5(a): `‖T‖ ≤ sup_n‖T_n‖`. -/
theorem norm_le_iSup (hT : IsLimitOp 𝔗 ι T) : ‖T‖ ≤ ⨆ n, ‖𝔗.T n‖ := by
  refine opNorm_le_bound _ (Real.iSup_nonneg fun n => norm_nonneg _) fun x => ?_
  refine le_of_tendsto (hT x).norm (Eventually.of_forall fun n => ?_)
  refine (lift ι n (𝔗.T n)).le_of_opNorm_le ?_ x
  exact (norm_lift_le n _).trans (le_ciSup 𝔗.bddAbove_norm_T n)

/-- (3.8), first half: `ι_mp(T_m)ι_m^* → p(T)` strongly. -/
theorem tendsto_aeval (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) (p : ℂ[X]) (x : L2) :
    Tendsto (fun m => lift ι m (aeval (𝔗.T m) p) x) atTop (𝓝 (aeval T p x)) :=
  tendsto_lift_aeval hι 𝔗.norm_T_le' hT p x

/-- (3.8), second half: `ι_mp(T_m)^*ι_m^* → p(T)^*` strongly. -/
theorem tendsto_adjoint_aeval (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) (p : ℂ[X])
    (x : L2) : Tendsto (fun m => lift ι m (ContinuousLinearMap.adjoint (aeval (𝔗.T m) p)) x) atTop
      (𝓝 (ContinuousLinearMap.adjoint (aeval T p) x)) := by
  have := tendsto_lift_aeval hι (A := fun n => ContinuousLinearMap.adjoint (𝔗.T n))
    (fun n => by rw [LinearIsometryEquiv.norm_map]; exact 𝔗.norm_T_le' n) (hT.adjoint hι)
    (conjPoly p) x
  simpa only [aeval_adjoint_conjPoly] using this

/-- **(3.3), first norm**: `‖p(T)ι_n − ι_np(T_n)‖ ≤ η̃_n|p|₁` for `deg p ≤ d_n`. -/
theorem transfer (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval T p ∘L (ι n).toContinuousLinearMap - (ι n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖ ≤
      𝔗.etaTail n * l1 p :=
  norm_limit_comp_iota_sub_le hι (A := fun j => aeval (𝔗.T j) p)
    (fun j hj => 𝔗.H1_fwd j p (hp.trans (𝔗.d_le_of_le hj))) (hT.tendsto_aeval hι p)

/-- **(3.3), second norm**: `‖p(T)^*ι_n − ι_np(T_n)^*‖ ≤ η̃_n|p|₁` for `deg p ≤ d_n`. -/
theorem transfer_adjoint (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖ContinuousLinearMap.adjoint (aeval T p) ∘L (ι n).toContinuousLinearMap -
        (ι n).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval (𝔗.T n) p)‖ ≤
      𝔗.etaTail n * l1 p :=
  norm_limit_comp_iota_sub_le hι (A := fun j => ContinuousLinearMap.adjoint (aeval (𝔗.T j) p))
    (fun j hj => 𝔗.H1_adj j p (hp.trans (𝔗.d_le_of_le hj))) (hT.tendsto_adjoint_aeval hι p)

/-- **(3.4)**: `‖p(T)‖ ≤ max{‖p(T_n)‖, (1+τ_n)|p|₁} + η̃_n|p|₁` for `deg p ≤ d_n`. -/
theorem norm_aeval_le (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) {n : ℕ} {p : ℂ[X]}
    (hp : p.natDegree ≤ 𝔗.d n) :
    ‖aeval T p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.etaTail n * l1 p := by
  have hl := Grid.l1_nonneg p
  refine opNorm_le_bound _ (add_nonneg ((norm_nonneg _).trans (le_max_left _ _))
    (mul_nonneg (𝔗.etaTail_nonneg n) hl)) fun x => ?_
  refine le_of_tendsto (hT.tendsto_aeval hι p x).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (lift ι m (aeval (𝔗.T m) p)).le_of_opNorm_le ((norm_lift_le m _).trans
    ((𝔗.norm_aeval_T_le hm hp).trans ?_)) x
  linarith [mul_nonneg (𝔗.etaTail_nonneg m) hl]

end IsLimitOp

/-- **Theorem 3.5(a)** (`thm:towers`). For every tower, and all embeddings `ι_n` with (3.2), there is exactly
one operator `T` on `ℓ²` with `ι_nT_nι_n^* → T` strongly. The convergence is strong-*, `‖T‖ ≤ sup_n‖T_n‖ ≤
1 + τ_0 + η̃_0`, and for every `n` and every polynomial `p` of degree at most `d_n` the estimates (3.3)
and (3.4) hold. -/
theorem HTower.limit_operator (𝔗 : HTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2)
    (hι : IsTowerEmbedding 𝔗 ι) :
    ∃ T : L2 →L[ℂ] L2,
      (∀ x : L2, Tendsto (fun n => ι n (𝔗.T n (adjoint (ι n).toContinuousLinearMap x)))
        atTop (𝓝 (T x))) ∧
      (∀ x : L2, Tendsto (fun n => ι n (adjoint (𝔗.T n) (adjoint (ι n).toContinuousLinearMap x)))
        atTop (𝓝 (adjoint T x))) ∧
      (∀ T' : L2 →L[ℂ] L2, IsLimitOp 𝔗 ι T' → T' = T) ∧
      BddAbove (Set.range fun n => ‖𝔗.T n‖) ∧
      ‖T‖ ≤ ⨆ n, ‖𝔗.T n‖ ∧ ⨆ n, ‖𝔗.T n‖ ≤ 1 + 𝔗.τ 0 + 𝔗.etaTail 0 ∧
      ∀ (n : ℕ) (p : ℂ[X]), p.natDegree ≤ 𝔗.d n →
        max ‖aeval T p ∘L (ι n).toContinuousLinearMap -
              (ι n).toContinuousLinearMap ∘L aeval (𝔗.T n) p‖
            ‖adjoint (aeval T p) ∘L (ι n).toContinuousLinearMap -
              (ι n).toContinuousLinearMap ∘L adjoint (aeval (𝔗.T n) p)‖ ≤ 𝔗.etaTail n * l1 p ∧
        ‖aeval T p‖ ≤ max ‖aeval (𝔗.T n) p‖ ((1 + 𝔗.τ n) * l1 p) + 𝔗.etaTail n * l1 p := by
  obtain ⟨T, hT⟩ := HTower.exists_isLimitOp hι
  exact ⟨T, hT, hT.adjoint hι, fun T' hT' => hT'.unique hT, 𝔗.bddAbove_norm_T, hT.norm_le_iSup,
    𝔗.iSup_norm_T_le, fun n p hp =>
      ⟨max_le (hT.transfer hι hp) (hT.transfer_adjoint hι hp), hT.norm_aeval_le hι hp⟩⟩

end InvSubset
