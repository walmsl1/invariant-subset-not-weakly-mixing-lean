import InvSubset.Dynamics.Witness
import InvSubset.Gadget.Poly
import InvSubset.IH.Tower.Limit

/-! Smoke tests on the trusted definitions of `Statement.lean` and on those of blocks, tests and towers in
`StatementAppendix.lean`. They are not part of the claim: they
guard against definitions that are accidentally empty, unsatisfiable or different from the paper's.

Paper labels: `thm:main` (Theorem 1.1), `def:tower` (Definition 3.3), `thm:towers` (Theorem 3.5),
`sec:intro` (Section 1), `sec:forms` (Section 2).

Contents.
* Blocks and tests: `(ℂ, 0, 1)` is a block; the zero polynomial is a test.
* Theorem 1.1: `R = (1−α)I + αT` is `f(T)`; the main statement type-checks.
* "Weakly mixing": on `ℓ²` the definition of Section 1 (`T ⊕ T` is topologically transitive), which `IsWeaklyMixing`
  has, holds if and only if `T ⊕ T` is hypercyclic, as the paper recalls there: `isWeaklyMixing_L2_iff`.
* Definition 3.3: an `HTower` can be written down from data that satisfy (H1)–(H5) in the form in
  which the paper states them; conversely the second sentence of (H4) follows from the partial sums
  (`HTower.H4_tsum`).
* **Leaving out (H6) does not enlarge the class of towers** (`HTower.exists_H6`): every `HTower`
  satisfies (H6) with `q_n = f` and `c_n = 1`. So `TowerCyclicity`, which speaks of all `HTower`s,
  says nothing beyond Theorem 3.5(b) for the towers of Definition 3.3 as printed, (H6) included. -/

open Polynomial Filter Topology
open scoped InnerProductSpace

namespace InvSubset

/-! ### Blocks and tests -/

/-- `(ℂ, 0, 1)` is a block of dimension `1` (the base level of every tower). -/
example : IsBlock (0 : ℂ →L[ℂ] ℂ) (1 : ℂ) 1 := by
  refine ⟨le_rfl, Module.finrank_self ℂ, pow_one _, ?_⟩
  rw [eq_top_iff]
  intro x _
  have h : x = x • ((0 : ℂ →L[ℂ] ℂ) ^ ((⟨0, Nat.one_pos⟩ : Fin 1) : ℕ)) (1 : ℂ) := by simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The zero polynomial is a test, so the sets of tests are never empty. -/
example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ)
    (hd : 1 ≤ d) (θ : ℝ) (hθ : 0 ≤ θ) : (0 : ℂ[X]) ∈ Tests t d θ :=
  ⟨dvd_zero _, by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hd, by simpa [l1] using hθ,
    by simp⟩

/-! ### The main statement -/

/-- The main statement and Theorem 3.5(b) type-check. (The implication is `mainTheorem_of_towerCyclicity`; both
sides are proved, and the theorem that is claimed is `MainTheorem`.) -/
example : Prop := TowerCyclicity → MainTheorem

/-- The operator `(1−α)I + αT` of `MainTheorem` is `f(T)` with `f(z) = (1−α) + αz`. -/
example (α : ℝ) (T : L2 →L[ℂ] L2) :
    aeval T (C ((1 - α : ℝ) : ℂ) + C ((α : ℝ) : ℂ) * X) =
      ((1 - α : ℝ) : ℂ) • (1 : L2 →L[ℂ] L2) + ((α : ℝ) : ℂ) • T := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-! ### "Weakly mixing" and "`T ⊕ T` is hypercyclic" -/

/-- On a separable complex Banach space `X ≠ 0`, `T` is weakly mixing, that is, `T ⊕ T` is topologically transitive
(Section 1, and `IsWeaklyMixing`), if and only if `T ⊕ T` is hypercyclic. The paper recalls this in Section 1. This is
Birkhoff's transitivity theorem for `T ⊕ T`. -/
theorem isWeaklyMixing_iff_exists_isHypercyclic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    IsWeaklyMixing T ↔ ∃ v : X × X, IsHypercyclic (T.prodMap T) v := by
  constructor
  · intro h
    have := UniformSpace.secondCountable_of_separable X
    refine (dense_of_mem_residual (eventually_residual_dense_orbit (T.prodMap T).continuous
      fun V hV hVne => dense_iff_inter_open.2 fun U hU hUne => ?_)).nonempty
    obtain ⟨n, _, ⟨v, hv, rfl⟩, hnv⟩ := h U V hU hV hUne hVne
    exact ⟨v, hv, Set.mem_iUnion.2 ⟨n, hnv⟩⟩
  · rintro ⟨v, hv⟩ U V hU hV hUne hVne
    obtain ⟨m, -, hm⟩ := hv.exists_ge_mem 0 hU hUne
    obtain ⟨n, hn, hnV⟩ := hv.exists_ge_mem m hV hVne
    refine ⟨n - m, _, ⟨_, hm, rfl⟩, ?_⟩
    change (⇑(T.prodMap T))^[n - m] ((⇑(T.prodMap T))^[m] v) ∈ V
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hn]

/-- `ℓ²` is separable: the finite combinations of the vectors `b_j` are dense. -/
theorem separableSpace_L2 : TopologicalSpace.SeparableSpace L2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (((Set.countable_range unitVec).isSeparable.span (R := ℂ)).closure).mono fun x _ => ?_
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x) (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  have h : lp.single 2 j (x j) = x j • unitVec j := by
    rw [unitVec, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **"Weakly mixing" on `ℓ²`**: the definition of Section 1, which `IsWeaklyMixing` has, holds if and only if
`T ⊕ T` is hypercyclic. So for `R` and `R⁻¹` in `MainTheorem`, "not weakly mixing" says that
`R ⊕ R` and `R⁻¹ ⊕ R⁻¹` are not hypercyclic. -/
theorem isWeaklyMixing_L2_iff (T : L2 →L[ℂ] L2) :
    IsWeaklyMixing T ↔ ∃ v : L2 × L2, IsHypercyclic (T.prodMap T) v := by
  have := separableSpace_L2
  have : Nontrivial L2 := ⟨unitVec 0, 0, fun h => by
    have := lp.norm_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) 0 (1 : ℂ)
    rw [← unitVec, h, norm_zero, norm_one] at this
    exact zero_ne_one this⟩
  exact isWeaklyMixing_iff_exists_isHypercyclic T

/-! ### Towers -/

/-- An `HTower` can be written down: data that satisfy (H1)–(H5) as the paper prints them (the
maximum of two norms in (H1), an infinite sum in (H4), a minimum in (H5)) give an `HTower`. -/
noncomputable example (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)] (d : ℕ → ℕ)
    (T : ∀ n, K n →L[ℂ] K n) (e : ∀ n, K n)
    (block : ∀ n, IsBlock (T n) (e n) (d n) ∧ ‖e n‖ = 1) (base : d 0 = 1 ∧ T 0 = 0)
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (Wp Wm : ∀ n, K (n + 1) →L[ℂ] K n) (τ η θ ν μ : ℕ → ℝ)
    (hτ : Antitone τ ∧ ∀ n, τ n ∈ Set.Ioc (0 : ℝ) 1)
    (hη : ∀ n, η (n + 1) ∈ Set.Ioc (0 : ℝ) ((1 / 2) ^ (n + 1)))
    (hθ : ∀ n, θ n ∈ Set.Ioc (0 : ℝ) 1) (hν : ∀ n, 0 < ν (n + 1))
    (hμ : ∀ n, n % 3 = 0 → 0 < μ (n + 1))
    (H1 : ∀ n (p : ℂ[X]), p.degree ≤ d n →
      max ‖aeval (T (n + 1)) p ∘L (V n).toContinuousLinearMap -
            (V n).toContinuousLinearMap ∘L aeval (T n) p‖
          ‖ContinuousLinearMap.adjoint (aeval (T (n + 1)) p) ∘L (V n).toContinuousLinearMap -
            (V n).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval (T n) p)‖ ≤
        η (n + 1) * l1 p ∧
      ‖aeval (T (n + 1)) p‖ ≤ max ‖aeval (T n) p‖ ((1 + τ n) * l1 p) + η (n + 1) * l1 p)
    (H2 : (∀ n, d n ≤ d (n + 1)) ∧ Tendsto d atTop atTop)
    (H3 : ∀ n, Wp n ∘L (V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (K n) ∧
      Wm n ∘L (V n).toContinuousLinearMap = ContinuousLinearMap.id ℂ (K n) ∧
      ∀ v, 1 / 2 * (‖Wp n v‖ ^ 2 + ‖Wm n v‖ ^ 2) ≤ ‖v‖ ^ 2)
    (H4 : ∀ n, ∀ pp ∈ Tests (T n) (d n) (θ n), ∀ pm ∈ Tests (T n) (d n) (θ n),
      ∃ g ∈ Tests (T (n + 1)) (d (n + 1)) (θ (n + 1)),
        ‖aeval (T (n + 1)) g - (1 / 2 : ℂ) •
          (ContinuousLinearMap.adjoint (Wp n) ∘L aeval (T n) pp ∘L Wp n +
            ContinuousLinearMap.adjoint (Wm n) ∘L aeval (T n) pm ∘L Wm n)‖ ≤ ν (n + 1))
    (H4' : ∀ n₀, n₀ % 3 = 0 → Summable (fun j => ν (n₀ + 2 + j)) ∧
      ∑' j, ν (n₀ + 2 + j) ≤ μ (n₀ + 1) / 4)
    (H5 : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), max ‖v‖ ‖w‖ ≤ 2 → 1 / 2 ≤ min ‖Wm n v‖ ‖Wp n w‖ →
      ∃ g ∈ Tests (T (n + 1)) (d (n + 1)) (θ (n + 1)),
        μ (n + 1) ≤ (⟪w, aeval (T (n + 1)) g v⟫_ℂ).re) : HTower where
  K := K
  d := d
  T := T
  e := e
  isBlock n := (block n).1
  e_norm n := (block n).2
  d_zero := base.1
  T_zero := base.2
  V := V
  Wp := Wp
  Wm := Wm
  τ := τ
  η := η
  θ := θ
  ν := ν
  μ := μ
  τ_pos n := (hτ.2 n).1
  τ_le_one n := (hτ.2 n).2
  τ_anti := hτ.1
  η_pos n := (hη n).1
  η_le n := (hη n).2
  θ_pos n := (hθ n).1
  θ_le_one n := (hθ n).2
  ν_pos := hν
  μ_pos := hμ
  H1_fwd n p hp := (le_max_left _ _).trans (H1 n p (natDegree_le_iff_degree_le.1 hp)).1
  H1_adj n p hp := (le_max_right _ _).trans (H1 n p (natDegree_le_iff_degree_le.1 hp)).1
  H1_norm n p hp := (H1 n p (natDegree_le_iff_degree_le.1 hp)).2
  H2_mono := H2.1
  H2_tendsto := H2.2
  H3_Wp n v := DFunLike.congr_fun (H3 n).1 v
  H3_Wm n v := DFunLike.congr_fun (H3 n).2.1 v
  H3_bessel n v := by have := (H3 n).2.2 v; linarith
  H4 n pp pm hpp hpm := H4 n pp hpp pm hpm
  H4_tail n₀ h₀ N := by
    obtain ⟨hs, hle⟩ := H4' n₀ h₀
    rw [Finset.sum_Ico_eq_sum_range]
    refine (hs.sum_le_tsum _ fun j _ => ?_).trans hle
    have := hν (n₀ + 1 + j)
    rw [show n₀ + 2 + j = n₀ + 1 + j + 1 by ring]
    exact this.le
  H5 n hn v w hv hw h1 h2 := H5 n hn v w (max_le hv hw) (le_min h1 h2)

namespace HTower

variable (𝔗 : HTower)

/-- (H4), second sentence, as the paper prints it: `Σ_{j ≥ n₀+2} ν_j ≤ μ_{n₀+1}/4`, a convergent
series. -/
theorem H4_tsum {n₀ : ℕ} (h₀ : n₀ % 3 = 0) :
    Summable (fun j => 𝔗.ν (n₀ + 2 + j)) ∧ ∑' j, 𝔗.ν (n₀ + 2 + j) ≤ 𝔗.μ (n₀ + 1) / 4 := by
  have hnn : ∀ j, 0 ≤ 𝔗.ν (n₀ + 2 + j) := fun j => by
    rw [show n₀ + 2 + j = n₀ + 1 + j + 1 by ring]; exact (𝔗.ν_pos _).le
  have hb : ∀ N, ∑ j ∈ Finset.range N, 𝔗.ν (n₀ + 2 + j) ≤ 𝔗.μ (n₀ + 1) / 4 := fun N => by
    have := 𝔗.H4_tail n₀ h₀ (n₀ + 2 + N)
    rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at this
  exact ⟨summable_of_sum_range_le hnn hb, Real.tsum_le_of_sum_range_le hnn hb⟩

/-- (H5) at the level `0` forces `d_1 ≥ 3`: a nonzero polynomial of `z²ℂ[z]` of degree less than
`d_1` exists. -/
theorem three_le_d_one : 3 ≤ 𝔗.d 1 := by
  have hv : ‖𝔗.V 0 (𝔗.e 0)‖ = 1 := by rw [LinearIsometry.norm_map, 𝔗.e_norm]
  obtain ⟨g, ⟨hg2, hgd, -, -⟩, hμ⟩ := 𝔗.H5 0 rfl (𝔗.V 0 (𝔗.e 0)) (𝔗.V 0 (𝔗.e 0))
    (by rw [hv]; norm_num) (by rw [hv]; norm_num)
    (by rw [𝔗.H3_Wm, 𝔗.e_norm]; norm_num) (by rw [𝔗.H3_Wp, 𝔗.e_norm]; norm_num)
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := 𝔗.μ_pos 0 rfl
    simp only [map_zero, zero_apply, inner_zero_right, Complex.zero_re] at hμ
    linarith
  have h2 : 2 ≤ g.natDegree := by simpa using natDegree_le_of_dvd hg2 hg0
  exact lt_of_le_of_lt h2 hgd

theorem three_le_d {n : ℕ} (hn : 1 ≤ n) : 3 ≤ 𝔗.d n :=
  𝔗.three_le_d_one.trans (monotone_nat_of_le_succ 𝔗.H2_mono hn)

/-- **(H6) of Definition 3.3 is automatic for suitable `q_n`, `c_n`.** For every `HTower` the choice
`q_n = f`, `c_n = 1` satisfies (H6), with `f(z) = (1−α) + αz`: it is (H1) for the polynomial `f`,
whose coefficient norm is `1` and whose degree is less than `d_n` at the levels `n ≡ 2 (mod 3)`. So
the towers of Definition 3.3 with (H6) and the `HTower`s are the same objects, up to the choice of
`q_n`, `c_n`, which Theorem 3.5(b) does not mention. -/
theorem exists_H6 {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    let f : ℂ[X] := C ((1 - α : ℝ) : ℂ) + C ((α : ℝ) : ℂ) * X
    ∃ (q : ℕ → ℂ[X]) (c : ℕ → ℕ), ∀ n, n % 3 = 2 →
      (q n).natDegree < 𝔗.d n ∧ 1 ≤ c n ∧ c n ≤ 𝔗.d (n + 1) ∧
      ‖(aeval (𝔗.T (n + 1)) f ^ c n) ∘L (𝔗.V n).toContinuousLinearMap -
          (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) (q n)‖ ≤ 𝔗.η (n + 1) ∧
      ‖ContinuousLinearMap.adjoint (aeval (𝔗.T (n + 1)) f ^ c n) ∘L
            (𝔗.V n).toContinuousLinearMap -
          (𝔗.V n).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval (𝔗.T n) (q n))‖ ≤
        𝔗.η (n + 1) ∧
      ‖aeval (𝔗.T (n + 1)) f ^ c n‖ ≤
        max ‖aeval (𝔗.T n) (q n)‖ ((1 + 𝔗.τ n) * l1 (q n)) + 𝔗.η (n + 1) := by
  intro f
  have hl1 : l1 f ≤ 1 := by
    have h1 : l1 (C ((1 - α : ℝ) : ℂ)) = 1 - α := by
      have := Gadget.l1_C_mul_X_pow ((1 - α : ℝ) : ℂ) 0
      rw [pow_zero, mul_one] at this
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : l1 (C ((α : ℝ) : ℂ) * X) = α := by
      have := Gadget.l1_C_mul_X_pow ((α : ℝ) : ℂ) 1
      rw [pow_one] at this
      rw [this, Complex.norm_real, Real.norm_of_nonneg hα0.le]
    calc l1 f ≤ _ := Gadget.l1_add_le _ _
      _ = 1 := by rw [h1, h2]; ring
  have hdeg : f.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  refine ⟨fun _ => f, fun _ => 1, fun n hn => ?_⟩
  have hd : 3 ≤ 𝔗.d n := 𝔗.three_le_d (by omega)
  have hη := 𝔗.η_pos n
  have hηl : 𝔗.η (n + 1) * l1 f ≤ 𝔗.η (n + 1) := mul_le_of_le_one_right hη.le hl1
  have hfd : f.natDegree ≤ 𝔗.d n := by omega
  simp only [pow_one]
  exact ⟨by omega, le_rfl, le_trans (by omega) (𝔗.H2_mono n), (𝔗.H1_fwd n f hfd).trans hηl,
    (𝔗.H1_adj n f hfd).trans hηl, (𝔗.H1_norm n f hfd).trans (by gcongr)⟩

end HTower

end InvSubset
