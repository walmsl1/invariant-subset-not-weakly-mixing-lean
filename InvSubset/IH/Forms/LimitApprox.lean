import InvSubset.Forms.Limit

/-!
# From block forms to a form on the limit, with summable errors (paper Lemma 2.5)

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

Lean names.
* `exists_limitForm_approx`: Lemma 2.5 as printed, with `sup_n ‖β_n‖ ≤ M` in the form
  `‖β_n(x,y)‖ ≤ M‖x‖‖y‖`, `0 ≤ M`.
* `exists_limitForm_approx_of_formNorm_le`: the same with `formNorm β_n ≤ M`.

The tail `Σ_{j≥n} ε_j` is `∑' j, ε (n + j)`, and `Σ ε_n < ∞` is `Summable ε`. That `ε_n ≥ 0` is not
assumed and not used. The other conventions are those of `InvSubset/Forms/Limit.lean`, which has the case
`ε_n = 0`; its helper lemmas are used here.

The proof is the paper's (`DEVIATIONS.md`, IH1.1 and IH1.3). Put `b_n(x, y) = β_n(ι_n^* x, ι_n^* y)` on `H`
(`approxForm`; the paper's `β̃_n`) and define `β(x, y) = lim_n b_n(x, y)`.
1. If `x, y ∈ ι_m K_m`, then `|b_{n+1}(x, y) − b_n(x, y)| ≤ ε_n ‖x‖ ‖y‖` for `n ≥ m`, by (2.1)
   (`norm_approxForm_succ_sub_le`). So the limit exists on the dense union, and it satisfies (2.2).
2. The `b_n` are uniformly bounded by `M`, so the limit exists on `H × H`, with `‖β‖ ≤ M`.
3. Balance, on all of `H` at once: `b_n(T̃_n x, y) = b_n(x, T̃_n y)` with `T̃_n = ι_n T_n ι_n^*`
   (`approxForm_balanced`), and `|b_n(T̃_n x, y) − b_n(T x, y)| ≤ M ‖T̃_n x − T x‖ ‖y‖ → 0`. No bound on
   the `‖T_n‖` is needed.
4. Uniqueness: (2.2) at level `n → ∞` on the union, then density.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

section LimitApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
  [∀ n, FiniteDimensional ℂ (K n)]
  (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (ι : ∀ n, K n →ₗᵢ[ℂ] H)
  (hιV : ∀ n x, ι (n + 1) (V n x) = ι n x)

/-- `b_n(ι_n x, ι_n y) = β_n(x, y)`. -/
theorem approxForm_apply_iota (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (n : ℕ) (x y : K n) :
    approxForm ι β n (ι n x) (ι n y) = β n x y := by
  rw [approxForm_apply, isoAdj_apply_self, isoAdj_apply_self]

include hιV in
/-- `|b_{n+1}(x, y) − b_n(x, y)| ≤ ε_n ‖x‖ ‖y‖` for `x, y ∈ ι_m K_m` and `n ≥ m`: this is (2.1) on
`ι_n K_n`, which contains `ι_m K_m`. -/
theorem norm_approxForm_succ_sub_le (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) {ε : ℕ → ℝ}
    (hcompat : ∀ n x y, ‖β (n + 1) (V n x) (V n y) - β n x y‖ ≤ ε n * ‖x‖ * ‖y‖) {m n : ℕ}
    (hmn : m ≤ n) (u v : K m) :
    ‖approxForm ι β (n + 1) (ι m u) (ι m v) - approxForm ι β n (ι m u) (ι m v)‖ ≤
      ε n * ‖u‖ * ‖v‖ := by
  obtain ⟨u', hu'⟩ := exists_lift_of_le V ι hιV hmn u
  obtain ⟨v', hv'⟩ := exists_lift_of_le V ι hιV hmn v
  have hu : ‖u'‖ = ‖u‖ := by rw [← (ι n).norm_map, hu', (ι m).norm_map]
  have hv : ‖v'‖ = ‖v‖ := by rw [← (ι n).norm_map, hv', (ι m).norm_map]
  have h1 : approxForm ι β (n + 1) (ι n u') (ι n v') = β (n + 1) (V n u') (V n v') := by
    rw [← hιV n u', ← hιV n v', approxForm_apply_iota]
  rw [← hu', ← hv', h1, approxForm_apply_iota, ← hu, ← hv]
  exact hcompat n u' v'

include hιV in
/-- For every `x, y ∈ H` the sequence `b_n(x, y)` is Cauchy: on the dense union by the summable errors,
and everywhere by the uniform bound `M`. -/
theorem cauchySeq_approxForm_of_summable (hdense : Dense (⋃ n, Set.range (ι n)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) {ε : ℕ → ℝ} (hε : Summable ε)
    (hcompat : ∀ n x y, ‖β (n + 1) (V n x) (V n y) - β n x y‖ ≤ ε n * ‖x‖ * ‖y‖)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) (x y : H) :
    CauchySeq fun n => approxForm ι β n x y := by
  rw [Metric.cauchySeq_iff']
  intro r hr
  set S := ‖x‖ + ‖y‖ + 1 with hS
  have hS0 : 0 < S := by positivity
  set δ := min 1 (r / (4 * (M + 1) * S)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδr : M * δ * S ≤ r / 4 := by
    calc M * δ * S ≤ (M + 1) * (r / (4 * (M + 1) * S)) * S := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = r / 4 := by field_simp
  obtain ⟨x', hx'D, hxx'⟩ := Metric.mem_closure_iff.1 (hdense x) δ hδ0
  obtain ⟨y', hy'D, hyy'⟩ := Metric.mem_closure_iff.1 (hdense y) δ hδ0
  obtain ⟨m, u, v, rfl, rfl⟩ := exists_common_level V ι hιV hx'D hy'D
  rw [dist_eq_norm] at hxx' hyy'
  -- on the dense union
  have hcD : CauchySeq fun k => approxForm ι β (k + m) (ι m u) (ι m v) := by
    refine cauchySeq_of_dist_le_of_summable (fun k => ε (k + m) * ‖u‖ * ‖v‖) (fun k => ?_)
      ((((summable_nat_add_iff m).2 hε).mul_right _).mul_right _)
    rw [dist_comm, dist_eq_norm, Nat.succ_eq_add_one, Nat.add_right_comm]
    exact norm_approxForm_succ_sub_le V ι hιV β hcompat (Nat.le_add_left m k) u v
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hcD (r / 4) (by positivity)
  refine ⟨N + m, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left m N).trans hn)
  have h0 := hN k (by omega)
  have l1 := norm_approxForm_sub_le ι β hM0 hM (k + m) x y _ _ hδ1 hxx'.le hyy'.le
  have l2 := norm_approxForm_sub_le ι β hM0 hM (N + m) x y _ _ hδ1 hxx'.le hyy'.le
  rw [← dist_eq_norm] at l1 l2
  rw [dist_comm] at l2
  have := dist_triangle4 (approxForm ι β (k + m) x y) (approxForm ι β (k + m) (ι m u) (ι m v))
    (approxForm ι β (N + m) (ι m u) (ι m v)) (approxForm ι β (N + m) x y)
  linarith

/-- `b_n` is balanced for `ι_n T_n ι_n^*`, on all of `H`. -/
theorem approxForm_balanced (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (Tn : ∀ n, K n →L[ℂ] K n) (n : ℕ)
    (hbal : IsBalanced (β n) (Tn n)) (x y : H) :
    approxForm ι β n (ι n (Tn n (isoAdj (ι n) x))) y =
      approxForm ι β n x (ι n (Tn n (isoAdj (ι n) y))) := by
  simp only [approxForm_apply, isoAdj_apply_self]
  exact hbal _ _

include hιV in
/-- **Paper Lemma 2.5.** -/
theorem exists_limitForm_approx (T : H →L[ℂ] H) (Tn : ∀ n, K n →L[ℂ] K n)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (hconv : ∀ x : H, Tendsto
      (fun n => ι n (Tn n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
      atTop (𝓝 (T x)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (hbal : ∀ n, IsBalanced (β n) (Tn n))
    {ε : ℕ → ℝ} (hε : Summable ε)
    (hcompat : ∀ n x y, ‖β (n + 1) (V n x) (V n y) - β n x y‖ ≤ ε n * ‖x‖ * ‖y‖)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n x y, ‖β n x y‖ ≤ M * ‖x‖ * ‖y‖) :
    ∃ b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ,
      (∀ n (x y : K n), ‖b (ι n x) (ι n y) - β n x y‖ ≤ (∑' j, ε (n + j)) * ‖x‖ * ‖y‖) ∧
      (∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖) ∧
      IsBalanced b T ∧
      ∀ b' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ, (∃ C, ∀ x y, ‖b' x y‖ ≤ C * ‖x‖ * ‖y‖) →
        (∀ n (x y : K n), ‖b' (ι n x) (ι n y) - β n x y‖ ≤ (∑' j, ε (n + j)) * ‖x‖ * ‖y‖) →
        b' = b := by
  set A := approxForm ι β
  have hcs := cauchySeq_approxForm_of_summable V ι hιV hdense β hε hcompat hM0 hM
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
  have hbL : ∀ x y, Tendsto (fun n => A n x y) atTop (𝓝 (b x y)) := hL
  -- the estimate (2.2)
  have hest : ∀ n (x y : K n),
      ‖b (ι n x) (ι n y) - β n x y‖ ≤ (∑' j, ε (n + j)) * ‖x‖ * ‖y‖ := by
    intro n x y
    have hs : Summable fun j => ε (n + j) := by
      simpa only [add_comm n] using (summable_nat_add_iff n).2 hε
    have h := dist_le_tsum_of_dist_le_of_tendsto₀ (f := fun k => A (n + k) (ι n x) (ι n y))
      (fun k => ε (n + k) * ‖x‖ * ‖y‖)
      (fun k => by
        rw [dist_comm, dist_eq_norm]
        exact norm_approxForm_succ_sub_le V ι hιV β hcompat (Nat.le_add_right n k) x y)
      ((hs.mul_right _).mul_right _)
      ((hbL (ι n x) (ι n y)).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id))
    rw [tsum_mul_right, tsum_mul_right, dist_comm, dist_eq_norm] at h
    simpa only [Nat.add_zero, A, approxForm_apply_iota] using h
  -- the bound
  have hbound : ∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖ := fun x y =>
    le_of_tendsto' (hbL x y).norm fun n => norm_approxForm_le ι β hM0 hM n x y
  -- balance, on all of `H`
  have hbal' : IsBalanced b T := by
    intro x y
    have hd : ∀ z, Tendsto (fun n => ‖ι n (Tn n (isoAdj (ι n) z)) - T z‖) atTop (𝓝 0) := fun z =>
      tendsto_iff_norm_sub_tendsto_zero.1 (hconv z)
    have h1 : Tendsto (fun n => A n (ι n (Tn n (isoAdj (ι n) x))) y) atTop (𝓝 (b (T x) y)) := by
      refine (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using ((hd x).const_mul M).mul_const ‖y‖))).1 (hbL (T x) y)
      rw [dist_comm, dist_eq_norm, ← LinearMap.sub_apply, ← map_sub]
      exact norm_approxForm_le ι β hM0 hM n _ y
    have h2 : Tendsto (fun n => A n x (ι n (Tn n (isoAdj (ι n) y)))) atTop (𝓝 (b x (T y))) := by
      refine (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (by simpa using (hd y).const_mul (M * ‖x‖)))).1 (hbL x (T y))
      rw [dist_comm, dist_eq_norm, ← map_sub]
      exact norm_approxForm_le ι β hM0 hM n x _
    exact tendsto_nhds_unique h1
      (h2.congr fun n => (approxForm_balanced ι β Tn n (hbal n) x y).symm)
  refine ⟨b, hest, hbound, hbal', fun b' ⟨C, hC⟩ hest' => ?_⟩
  -- uniqueness
  refine eq_of_eqOn_dense b' b hC hbound hdense fun x hx y hy => ?_
  obtain ⟨m, u, v, rfl, rfl⟩ := exists_common_level V ι hιV hx hy
  have htail : Tendsto (fun n => (∑' j, ε (n + j)) * ‖u‖ * ‖v‖) atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add ε
    simp only [add_comm _ (_ : ℕ)] at h
    simpa using (h.mul_const ‖u‖).mul_const ‖v‖
  refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (hbL (ι m u) (ι m v))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htail
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨u', hu'⟩ := exists_lift_of_le V ι hιV hn u
  obtain ⟨v', hv'⟩ := exists_lift_of_le V ι hιV hn v
  have hu : ‖u'‖ = ‖u‖ := by rw [← (ι n).norm_map, hu', (ι m).norm_map]
  have hv : ‖v'‖ = ‖v‖ := by rw [← (ι n).norm_map, hv', (ι m).norm_map]
  rw [← hu', ← hv', ← hu, ← hv, norm_sub_rev]
  simp only [A, approxForm_apply_iota]
  exact hest' n u' v'

include hιV in
/-- **Paper Lemma 2.5**, with the hypothesis `sup_n ‖β_n‖ ≤ M` in terms of `formNorm`. -/
theorem exists_limitForm_approx_of_formNorm_le (T : H →L[ℂ] H) (Tn : ∀ n, K n →L[ℂ] K n)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (hconv : ∀ x : H, Tendsto
      (fun n => ι n (Tn n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
      atTop (𝓝 (T x)))
    (β : ∀ n, K n →ₗ[ℂ] K n →ₗ[ℂ] ℂ) (hbal : ∀ n, IsBalanced (β n) (Tn n))
    {ε : ℕ → ℝ} (hε : Summable ε)
    (hcompat : ∀ n x y, ‖β (n + 1) (V n x) (V n y) - β n x y‖ ≤ ε n * ‖x‖ * ‖y‖)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n, formNorm (β n) ≤ M) :
    ∃ b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ,
      (∀ n (x y : K n), ‖b (ι n x) (ι n y) - β n x y‖ ≤ (∑' j, ε (n + j)) * ‖x‖ * ‖y‖) ∧
      (∀ x y, ‖b x y‖ ≤ M * ‖x‖ * ‖y‖) ∧
      IsBalanced b T ∧
      ∀ b' : H →ₗ[ℂ] H →ₗ[ℂ] ℂ, (∃ C, ∀ x y, ‖b' x y‖ ≤ C * ‖x‖ * ‖y‖) →
        (∀ n (x y : K n), ‖b' (ι n x) (ι n y) - β n x y‖ ≤ (∑' j, ε (n + j)) * ‖x‖ * ‖y‖) →
        b' = b :=
  exists_limitForm_approx V ι hιV T Tn hdense hconv β hbal hε hcompat hM0
    fun n => (formNorm_le_iff (β n) hM0).1 (hM n)

end LimitApprox

end InvSubset
