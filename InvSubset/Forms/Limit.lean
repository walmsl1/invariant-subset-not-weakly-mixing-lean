import Statement
import InvSubset.Blocks.MatrixNorm

/-!
# From block forms to a form on the limit: the exact case of paper Lemma 2.5

Paper labels: `lem:limitform` (Lemma 2.5), "From block forms to a form on the limit" (Section 2.2),
 `eq:almostcompat` (2.1), `eq:limitform` (2.2).

Paper (`inverse_hyp.tex`), Section 2.2:

> **Lemma 2.5.** Let `H` be a Hilbert space and `T` an operator on `H`. For `n ≥ 0` let `K_n` be a
> finite-dimensional Hilbert space with an operator `T_n`, and let
> `V_n : K_n → K_{n+1}` and `ι_n : K_n → H` be isometries with `ι_{n+1} V_n = ι_n`, such that
> `⋃_n ι_n K_n` is dense in `H` and `ι_n T_n ι_n^* → T` strongly. Let `β_n` be a bilinear form on
> `K_n` balanced for `T_n`, with `M := sup_n ‖β_n‖ < ∞` and
>   `|β_{n+1}(V_n x, V_n y) − β_n(x, y)| ≤ ε_n ‖x‖ ‖y‖` `(x, y ∈ K_n, n ≥ 0)`, `Σ_{n≥0} ε_n < ∞`. (2.1)
> Then there is a unique bounded bilinear form `β` on `H` with
>   `|β(ι_n x, ι_n y) − β_n(x, y)| ≤ (Σ_{j≥n} ε_j) ‖x‖ ‖y‖` for all `n ≥ 0` and `x, y ∈ K_n`.     (2.2)
> Moreover `‖β‖ ≤ M`, and `β` is balanced for `T`.

**What this file proves.** Only the case `ε_n = 0` for all `n`: exact compatibility
`β_{n+1}(V_n x, V_n y) = β_n(x, y)`, with the conclusion `β(ι_n x, ι_n y) = β_n(x, y)`.
Lemma 2.5 with summable errors is `exists_limitForm_approx` in `InvSubset/IH/Forms/LimitApprox.lean`, which
uses the helper lemmas of this file.

Lean: `exists_limitForm` (hypothesis `∀ n x y, ‖β_n(x,y)‖ ≤ M‖x‖‖y‖` with `0 ≤ M`), and
`exists_limitForm_of_formNorm_le` (hypothesis `formNorm β_n ≤ M`). The strong convergence is stated
exactly as in `TowerCyclicity`: `ι_n (T_n (ι_n^* x)) → T x` for every `x`. "Bounded" for the
competitor in the uniqueness clause is `∃ C, ∀ x y, ‖β'(x,y)‖ ≤ C‖x‖‖y‖`; the bound for `β` itself is
`‖β(x,y)‖ ≤ M‖x‖‖y‖`, i.e. `‖β‖ ≤ M`.

Proof route (DEVIATIONS R9): as in the paper, `β(x, y) = lim_n β_n(ι_n^* x, ι_n^* y)` on all of `H`. In the
exact case the sequence is eventually equal to `β_m(u, v)` when `x = ι_m u`, `y = ι_m v` (because
`ι_n^* ι_m u = V_{n,m} u`), and it is uniformly Lipschitz on bounded sets, hence Cauchy. Balancedness is
proved on `𝒟 = ⋃ ι_n K_n` first and passes to `H` by continuity; the paper, and `LimitApprox.lean`, prove
it on all of `H` at once.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Continuity of bounded bilinear forms -/

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem continuous_left_of_bound (b : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) (y : E) : Continuous fun x => b x y :=
  (LinearMap.mkContinuous (b.flip y) (C * ‖y‖) fun x => (h x y).trans_eq (by ring)).continuous

theorem continuous_right_of_bound (b : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) (x : E) : Continuous fun y => b x y :=
  (LinearMap.mkContinuous (b x) (C * ‖x‖) fun y => h x y).continuous

/-- Two bounded bilinear forms that agree on `D × D`, `D` dense, are equal. -/
theorem eq_of_eqOn_dense (b b' : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) {C C' : ℝ}
    (h : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) (h' : ∀ x y, ‖b' x y‖ ≤ C' * ‖x‖ * ‖y‖) {D : Set E}
    (hD : Dense D) (heq : ∀ x ∈ D, ∀ y ∈ D, b x y = b' x y) : b = b' := by
  have step1 : ∀ y ∈ D, ∀ x, b x y = b' x y := fun y hy =>
    congrFun ((continuous_left_of_bound b h y).ext_on hD (continuous_left_of_bound b' h' y)
      fun x hx => heq x hx y hy)
  have step2 : ∀ x y, b x y = b' x y := fun x =>
    congrFun ((continuous_right_of_bound b h x).ext_on hD (continuous_right_of_bound b' h' x)
      fun y hy => step1 y hy x)
  exact LinearMap.ext₂ step2

end Bounded

/-! ### The limit form -/

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, FiniteDimensional ℂ (K n)]

/-- `ι^*` for an isometry `ι`. -/
abbrev isoAdj {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (ι : L →ₗᵢ[ℂ] H) : H →L[ℂ] L :=
  ContinuousLinearMap.adjoint ι.toContinuousLinearMap

omit [CompleteSpace H] in
theorem isoAdj_apply_self {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [CompleteSpace H] (ι : L →ₗᵢ[ℂ] H) (u : L) : isoAdj ι (ι u) = u := by
  refine ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.inner_map_map]

omit [CompleteSpace H] in
theorem norm_isoAdj_apply_le {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [CompleteSpace H] (ι : L →ₗᵢ[ℂ] H) (x : H) : ‖isoAdj ι x‖ ≤ ‖x‖ := by
  have h1 : ‖isoAdj ι‖ ≤ 1 := by
    rw [isoAdj, LinearIsometryEquiv.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le ι
  calc ‖isoAdj ι x‖ ≤ ‖isoAdj ι‖ * ‖x‖ := (isoAdj ι).le_opNorm x
    _ ≤ 1 * ‖x‖ := by gcongr
    _ = ‖x‖ := one_mul _

variable (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (ι : ∀ n, K n →ₗᵢ[ℂ] H)
  (hιV : ∀ n x, ι (n + 1) (V n x) = ι n x)

include hιV in
omit [CompleteSpace H] [∀ n, FiniteDimensional ℂ (K n)] in
/-- Every vector of `ι_m K_m` lies in `ι_n K_n` for `n ≥ m` (the paper's `V_{n,m}`). -/
theorem exists_lift_of_le {m n : ℕ} (hmn : m ≤ n) (u : K m) : ∃ u' : K n, ι n u' = ι m u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact ⟨u, rfl⟩
  | succ k ih =>
    obtain ⟨u', hu'⟩ := ih (Nat.le_add_right m k)
    exact ⟨V (m + k) u', (hιV _ _).trans hu'⟩

include hιV in
omit [CompleteSpace H] [∀ n, FiniteDimensional ℂ (K n)] in
/-- `β_n(V_{n,m}u, V_{n,m}v) = β_m(u, v)`, with `V_{n,m}u` characterized by `ι_n V_{n,m}u = ι_m u`. -/
theorem apply_lift_eq (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ)
    (hcompat : ∀ n x y, β (n + 1) (V n x) (V n y) = β n x y) {m n : ℕ} (hmn : m ≤ n)
    (u v : K m) (u' v' : K n) (hu : ι n u' = ι m u) (hv : ι n v' = ι m v) :
    β n u' v' = β m u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero =>
    show β m u' v' = β m u v
    rw [(ι m).injective hu, (ι m).injective hv]
  | succ k ih =>
    obtain ⟨u'', hu''⟩ := exists_lift_of_le V ι hιV (Nat.le_add_right m k) u
    obtain ⟨v'', hv''⟩ := exists_lift_of_le V ι hιV (Nat.le_add_right m k) v
    have e1 : u' = V (m + k) u'' := (ι _).injective (hu.trans ((hιV (m + k) u'').trans hu'').symm)
    have e2 : v' = V (m + k) v'' := (ι _).injective (hv.trans ((hιV (m + k) v'').trans hv'').symm)
    rw [e1, e2]
    exact (hcompat (m + k) u'' v'').trans (ih (Nat.le_add_right m k) u'' v'' hu'' hv'')

include hιV in
omit [CompleteSpace H] [∀ n, FiniteDimensional ℂ (K n)] in
/-- Two vectors of `𝒟 = ⋃ ι_n K_n` lie in a common `ι_n K_n`. -/
theorem exists_common_level {x y : H} (hx : x ∈ ⋃ n, Set.range (ι n))
    (hy : y ∈ ⋃ n, Set.range (ι n)) : ∃ n, ∃ u v : K n, ι n u = x ∧ ι n v = y := by
  obtain ⟨a, u, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, v, rfl⟩ := Set.mem_iUnion.1 hy
  obtain ⟨u', hu'⟩ := exists_lift_of_le V ι hιV (le_max_left a b) u
  obtain ⟨v', hv'⟩ := exists_lift_of_le V ι hιV (le_max_right a b) v
  exact ⟨max a b, u', v', hu', hv'⟩

/-- The approximating forms `b_n(x, y) = β_n(ι_n^* x, ι_n^* y)` on `H`. -/
def approxForm (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (n : ℕ) : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
  (β n).compl₁₂ (isoAdj (ι n)).toLinearMap (isoAdj (ι n)).toLinearMap

theorem approxForm_apply (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (n : ℕ) (x y : H) :
    approxForm ι β n x y = β n (isoAdj (ι n) x) (isoAdj (ι n) y) := rfl

include hιV in
/-- `b_n(ι_m u, ι_m v) = β_m(u, v)` for `n ≥ m`. -/
theorem approxForm_apply_of_le (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ)
    (hcompat : ∀ n x y, β (n + 1) (V n x) (V n y) = β n x y) {m n : ℕ} (hmn : m ≤ n)
    (u v : K m) : approxForm ι β n (ι m u) (ι m v) = β m u v := by
  obtain ⟨u', hu'⟩ := exists_lift_of_le V ι hιV hmn u
  obtain ⟨v', hv'⟩ := exists_lift_of_le V ι hιV hmn v
  rw [approxForm_apply, ← hu', ← hv', isoAdj_apply_self, isoAdj_apply_self]
  exact apply_lift_eq V ι hιV β hcompat hmn u v u' v' hu' hv'

theorem norm_approxForm_le (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) (n : ℕ) (x y : H) :
    ‖approxForm ι β n x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  rw [approxForm_apply]
  refine (hM n _ _).trans ?_
  have h1 := norm_isoAdj_apply_le (ι n) x
  have h2 := norm_isoAdj_apply_le (ι n) y
  gcongr

/-- A Lipschitz estimate for `b_n`, uniform in `n`. -/
theorem norm_approxForm_sub_le (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) (n : ℕ) (x y x' y' : H) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hx : ‖x - x'‖ ≤ δ) (hy : ‖y - y'‖ ≤ δ) :
    ‖approxForm ι β n x y - approxForm ι β n x' y'‖ ≤ M * δ * (‖x‖ + ‖y‖ + 1) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hx
  have hsplit : approxForm ι β n x y - approxForm ι β n x' y' =
      approxForm ι β n (x - x') y + approxForm ι β n x' (y - y') := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  have hx' : ‖x'‖ ≤ ‖x‖ + δ := by
    have := norm_sub_norm_le x' x
    rw [norm_sub_rev] at this
    linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have a1 := norm_approxForm_le ι β hM0 hM n (x - x') y
  have a2 := norm_approxForm_le ι β hM0 hM n x' (y - y')
  have b1 : M * ‖x - x'‖ * ‖y‖ ≤ M * δ * ‖y‖ := by gcongr
  have b2 : M * ‖x'‖ * ‖y - y'‖ ≤ M * (‖x‖ + δ) * δ := by gcongr
  have b3 : M * (‖x‖ + δ) * δ ≤ M * δ * (‖x‖ + 1) := by
    have : (‖x‖ + δ) * δ ≤ δ * (‖x‖ + 1) := by nlinarith [norm_nonneg x]
    calc M * (‖x‖ + δ) * δ = M * ((‖x‖ + δ) * δ) := by ring
      _ ≤ M * (δ * (‖x‖ + 1)) := by gcongr
      _ = M * δ * (‖x‖ + 1) := by ring
  nlinarith

include hιV in
/-- For every `x, y` the sequence `b_n(x, y)` is Cauchy. -/
theorem cauchySeq_approxForm (hdense : Dense (⋃ n, Set.range (ι n)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (hcompat : ∀ n x y, β (n + 1) (V n x) (V n y) = β n x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) (x y : H) :
    CauchySeq fun n => approxForm ι β n x y := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  set S := ‖x‖ + ‖y‖ + 1 with hS
  have hS0 : 0 < S := by positivity
  set δ := min 1 (ε / (4 * (M + 1) * S)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : M * δ * S ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (M + 1) * S) := min_le_right _ _
    have h2 : M * δ * S ≤ (M + 1) * δ * S := by gcongr; linarith
    have h3 : (M + 1) * δ * S ≤ (M + 1) * (ε / (4 * (M + 1) * S)) * S := by gcongr
    have h4 : (M + 1) * (ε / (4 * (M + 1) * S)) * S = ε / 4 := by
      field_simp
    linarith
  obtain ⟨x', hx'D, hxx'⟩ := Metric.mem_closure_iff.1 (hdense x) δ hδ0
  obtain ⟨y', hy'D, hyy'⟩ := Metric.mem_closure_iff.1 (hdense y) δ hδ0
  obtain ⟨N, u, v, rfl, rfl⟩ := exists_common_level V ι hιV hx'D hy'D
  rw [dist_eq_norm] at hxx' hyy'
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have e1 := approxForm_apply_of_le V ι hιV β hcompat hn u v
  have e2 := approxForm_apply_of_le V ι hιV β hcompat (le_refl N) u v
  have l1 := norm_approxForm_sub_le ι β hM0 hM n x y (ι N u) (ι N v) hδ1 hxx'.le hyy'.le
  have l2 := norm_approxForm_sub_le ι β hM0 hM N x y (ι N u) (ι N v) hδ1 hxx'.le hyy'.le
  have : approxForm ι β n x y - approxForm ι β N x y =
      (approxForm ι β n x y - approxForm ι β n (ι N u) (ι N v)) -
        (approxForm ι β N x y - approxForm ι β N (ι N u) (ι N v)) := by
    rw [e1, e2]; ring
  rw [this]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith

include hιV in
/-- **Paper Lemma 2.5.** -/
theorem exists_limitForm (T : H →L[ℂ] H) (Tn : ∀ n, K n →L[ℂ] K n)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (hconv : ∀ x : H, Tendsto
      (fun n => ι n (Tn n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
      atTop (𝓝 (T x)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (hbal : ∀ n, IsBalanced (β n) (Tn n))
    (hcompat : ∀ n x y, β (n + 1) (V n x) (V n y) = β n x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) :
    ∃ b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ,
      (∀ n (x y : K n), b (ι n x) (ι n y) = β n x y) ∧
      (∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖) ∧
      IsBalanced b T ∧
      ∀ b' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ, (∃ C, ∀ x y, ‖b' x y‖ ≤ C * ‖x‖ * ‖y‖) →
        (∀ n (x y : K n), b' (ι n x) (ι n y) = β n x y) → b' = b := by
  set A := approxForm ι β
  have hcs := cauchySeq_approxForm V ι hιV hdense β hcompat hM0 hM
  set L : H → H → ℂ := fun x y => limUnder atTop fun n => A n x y
  have hL : ∀ x y, Tendsto (fun n => A n x y) atTop (𝓝 (L x y)) := fun x y =>
    (hcs x y).tendsto_limUnder
  -- bilinearity of the limit
  let b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ L
    (fun x₁ x₂ y => tendsto_nhds_unique (hL (x₁ + x₂) y)
      (by simpa only [map_add, LinearMap.add_apply] using (hL x₁ y).add (hL x₂ y)))
    (fun c x y => tendsto_nhds_unique (hL (c • x) y)
      (by simpa only [map_smul, LinearMap.smul_apply] using (hL x y).const_smul c))
    (fun x y₁ y₂ => tendsto_nhds_unique (hL x (y₁ + y₂))
      (by simpa only [map_add] using (hL x y₁).add (hL x y₂)))
    (fun c x y => tendsto_nhds_unique (hL x (c • y))
      (by simpa only [map_smul] using (hL x y).const_smul c))
  have hb : ∀ x y, b x y = L x y := fun _ _ => rfl
  -- restriction to `ι_n K_n`
  have hrestr : ∀ n (x y : K n), b (ι n x) (ι n y) = β n x y := by
    intro n x y
    refine tendsto_nhds_unique (hL _ _) (tendsto_const_nhds.congr' ?_)
    exact eventually_atTop.2 ⟨n, fun m hm =>
      (approxForm_apply_of_le V ι hιV β hcompat hm x y).symm⟩
  -- the bound
  have hbound : ∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖ := fun x y =>
    le_of_tendsto' (hL x y).norm fun n => norm_approxForm_le ι β hM0 hM n x y
  have hD : ∀ {x y : H}, x ∈ ⋃ n, Set.range (ι n) → y ∈ ⋃ n, Set.range (ι n) →
      ∃ n, ∃ u v : K n, ι n u = x ∧ ι n v = y := fun hx hy => exists_common_level V ι hιV hx hy
  -- balanced on `𝒟`
  have hbalD : ∀ n (u v : K n), b (T (ι n u)) (ι n v) = b (ι n u) (T (ι n v)) := by
    intro n u v
    have hs := ((continuous_left_of_bound b hbound (ι n v)).tendsto _).comp (hconv (ι n u))
    have hr := ((continuous_right_of_bound b hbound (ι n u)).tendsto _).comp (hconv (ι n v))
    refine tendsto_nhds_unique hs (hr.congr' (eventually_atTop.2 ⟨n, fun N hN => ?_⟩))
    obtain ⟨u', hu'⟩ := exists_lift_of_le V ι hιV hN u
    obtain ⟨v', hv'⟩ := exists_lift_of_le V ι hιV hN v
    simp only [Function.comp_apply]
    rw [← hu', ← hv', isoAdj_apply_self, isoAdj_apply_self, hrestr, hrestr, hbal]
  -- balanced on `H`
  have hbal' : IsBalanced b T := by
    have hTb : ∀ x y, ‖(b.comp (T : H →ₗ[ℂ] H)) x y‖ ≤ (M * ‖T‖) * ‖x‖ * ‖y‖ := fun x y => by
      refine (hbound (T x) y).trans ?_
      have := T.le_opNorm x
      have : M * ‖T x‖ ≤ M * (‖T‖ * ‖x‖) := by gcongr
      nlinarith [norm_nonneg y]
    have hbT : ∀ x y, ‖(b.compl₂ (T : H →ₗ[ℂ] H)) x y‖ ≤ (M * ‖T‖) * ‖x‖ * ‖y‖ := fun x y => by
      refine (hbound x (T y)).trans ?_
      have := T.le_opNorm y
      have : M * ‖x‖ * ‖T y‖ ≤ M * ‖x‖ * (‖T‖ * ‖y‖) := by gcongr
      nlinarith [norm_nonneg y]
    have := eq_of_eqOn_dense _ _ hTb hbT hdense fun x hx y hy => by
      obtain ⟨n, u, v, rfl, rfl⟩ := hD hx hy
      exact hbalD n u v
    intro x y
    exact LinearMap.congr_fun₂ this x y
  refine ⟨b, hrestr, hbound, hbal', fun b' ⟨C, hC⟩ hrestr' => ?_⟩
  refine eq_of_eqOn_dense b' b hC hbound hdense fun x hx y hy => ?_
  obtain ⟨n, u, v, rfl, rfl⟩ := hD hx hy
  rw [hrestr', hrestr]

include hιV in
/-- **Paper Lemma 2.5**, with the hypothesis `sup_n ‖β_n‖ ≤ M` in terms of `formNorm`. -/
theorem exists_limitForm_of_formNorm_le (T : H →L[ℂ] H) (Tn : ∀ n, K n →L[ℂ] K n)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (hconv : ∀ x : H, Tendsto
      (fun n => ι n (Tn n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
      atTop (𝓝 (T x)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (hbal : ∀ n, IsBalanced (β n) (Tn n))
    (hcompat : ∀ n x y, β (n + 1) (V n x) (V n y) = β n x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n, formNorm (β n) ≤ M) :
    ∃ b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ,
      (∀ n (x y : K n), b (ι n x) (ι n y) = β n x y) ∧
      (∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖) ∧
      IsBalanced b T ∧
      ∀ b' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ, (∃ C, ∀ x y, ‖b' x y‖ ≤ C * ‖x‖ * ‖y‖) →
        (∀ n (x y : K n), b' (ι n x) (ι n y) = β n x y) → b' = b :=
  exists_limitForm V ι hιV T Tn hdense hconv β hbal hcompat hM0
    fun n => (formNorm_le_iff (β n) hM0).1 (hM n)

end Limit

end InvSubset
