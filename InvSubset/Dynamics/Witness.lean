import InvSubset.Dynamics.Criterion

/-!
# Dynamics: witness sequences give the Hypercyclicity Criterion; `T ⊕ T` is hypercyclic

Paper labels: `app:bcnr` (Appendix A), `thm:bw-witness` (Theorem A.1), `cor:bw-HC` (Corollary A.2).

Paper (`app_bcnr.tex`), Corollary A.2 without its last sentence, and the end of the first part of its proof:

> **Corollary A.2.** Let `T` be the limit operator of a tower with (B1) and (B2), and suppose that `T` is
> hypercyclic. Then `T` satisfies the Hypercyclicity Criterion; equivalently, `T ⊕ T` is hypercyclic. […]
>
> *Proof.* […] Theorem A.1 gives polynomials `Π_i` and vectors `w_i` with `Π_i(T)x₀ → 0`, `w_i → 0`, and
> `Π_i(T)w_i → x₀` as `i → ∞`. By [Grivaux 2019, Proposition 4.2], a hypercyclic operator with a cyclic vector `x₀` and
> such sequences satisfies the Hypercyclicity Criterion; the equivalence is [Bès–Peris 1999, Theorem 2.3].

Nothing is cited here. `X` is a complex Banach space.

* `satisfiesHC_of_witness`: [Grivaux 2019, Proposition 4.2]. The witnesses are given for each `ε > 0`, which
  is the same as giving sequences.
* `exists_isHypercyclic_prodMap`: the Criterion makes `T ⊕ T` hypercyclic. This is the direction of
  [Bès–Peris 1999, Theorem 2.3] that Corollary A.2 needs.

The proof has five steps.
1. In a space without isolated points a dense orbit stays dense without its first `N` points
   (`IsHypercyclic.dense_tail`). So hypercyclic vectors are dense (`IsHypercyclic.dense_setOf`).
2. From the witnesses, for nonempty open `U`, `V` and an open `W ∋ 0`, there is a polynomial `p` such that
   `p(T)U` meets `W` and `p(T)W` meets `V` (`exists_poly_of_witness`).
3. The same with a power `Tⁿ`, `n ≥ N`, in place of `p(T)` (`IsHypercyclic.exists_pow_of_poly`). This is
   the argument of [Grivaux 2005, Proposition 4.1, (iv) ⇒ (i)].
4. By Baire's theorem one hypercyclic vector `x` is, for every `k`, almost killed by some `Tⁿ`, `n ≥ k`, and
   almost the image under the same `Tⁿ` of a small vector. The Criterion holds on the orbit of `x`.
5. `T ⊕ T` is topologically transitive by `weaklyMixing_of_HC`, and `X × X` is separable since `X` has a
   dense orbit; Baire's theorem gives a dense orbit (`eventually_residual_dense_orbit`).

Separability of `X` is not assumed: it follows from the existence of a hypercyclic vector
(`IsHypercyclic.separableSpace`). Deviations: see `DEVIATIONS.md`, IH-12a.
-/

open Polynomial Filter Topology

namespace InvSubset

/-! ## Baire's theorem: dense orbits from transitivity -/

/-- **Birkhoff's transitivity theorem.** In a second countable Baire space, if the preimages under the
iterates of `f` of every nonempty open set have a dense union, then the points with a dense orbit form
a residual set. -/
theorem eventually_residual_dense_orbit {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    {f : Y → Y} (hf : Continuous f)
    (h : ∀ V : Set Y, IsOpen V → V.Nonempty → Dense (⋃ n : ℕ, f^[n] ⁻¹' V)) :
    ∀ᶠ y in residual Y, Dense (Set.range fun n : ℕ => f^[n] y) := by
  have hB := TopologicalSpace.isBasis_countableBasis Y
  have key : ∀ᶠ y in residual Y, ∀ V ∈ TopologicalSpace.countableBasis Y,
      y ∈ ⋃ n : ℕ, f^[n] ⁻¹' V := by
    refine (eventually_countable_ball (TopologicalSpace.countable_countableBasis Y)).2 fun V hV => ?_
    exact residual_of_dense_open
      (isOpen_iUnion fun n => (hB.isOpen hV).preimage (hf.iterate n))
      (h V (hB.isOpen hV) (TopologicalSpace.nonempty_of_mem_countableBasis hV))
  filter_upwards [key] with y hy
  refine hB.dense_iff.2 fun V hV _ => ?_
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hy V hV)
  exact ⟨_, hn, n, rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem iterate_add_apply_comm (T : X →L[ℂ] X) (m n : ℕ) (x : X) :
    (⇑T)^[n] ((⇑T)^[m] x) = (⇑T)^[m] ((⇑T)^[n] x) :=
  Function.Commute.iterate_iterate_self (⇑T) n m x

/-- `p(T)` commutes with the iterates of `T`. -/
theorem aeval_iterate_comm (T : X →L[ℂ] X) (p : ℂ[X]) (n : ℕ) (x : X) :
    aeval T p ((⇑T)^[n] x) = (⇑T)^[n] (aeval T p x) := by
  have h : aeval T p * T ^ n = T ^ n * aeval T p := by
    have := (Commute.all p (Polynomial.X ^ n)).map (aeval T)
    rwa [map_pow, aeval_X] at this
  rw [iterate_eq_pow]
  exact DFunLike.congr_fun h x

/-! ## Step 1: hypercyclic vectors -/

/-- A space with a hypercyclic vector is separable. -/
theorem IsHypercyclic.separableSpace {T : X →L[ℂ] X} {z : X} (hz : IsHypercyclic T z) :
    TopologicalSpace.SeparableSpace X :=
  ⟨⟨_, Set.countable_range _, hz⟩⟩

/-- A dense orbit stays dense without its first `N` points. -/
theorem IsHypercyclic.dense_tail [Nontrivial X] {T : X →L[ℂ] X} {z : X} (hz : IsHypercyclic T z)
    (N : ℕ) : Dense {y : X | ∃ n, N ≤ n ∧ (⇑T)^[n] z = y} := by
  have : ∀ x : X, NeBot (𝓝[≠] x) := Module.punctured_nhds_neBot ℂ X
  refine (Dense.sdiff_finite hz ((Set.finite_Iio N).image fun n => (⇑T)^[n] z)).mono ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  exact ⟨n, not_lt.1 fun h => hn ⟨n, h, rfl⟩, rfl⟩

/-- The orbit of a hypercyclic vector enters every nonempty open set at arbitrarily late times. -/
theorem IsHypercyclic.exists_ge_mem [Nontrivial X] {T : X →L[ℂ] X} {z : X} (hz : IsHypercyclic T z)
    (N : ℕ) {V : Set X} (hV : IsOpen V) (hne : V.Nonempty) : ∃ n, N ≤ n ∧ (⇑T)^[n] z ∈ V := by
  obtain ⟨_, hy, n, hn, rfl⟩ := (hz.dense_tail N).inter_open_nonempty V hV hne
  exact ⟨n, hn, hy⟩

/-- Every point of the orbit of a hypercyclic vector is hypercyclic. -/
theorem IsHypercyclic.iterate [Nontrivial X] {T : X →L[ℂ] X} {z : X} (hz : IsHypercyclic T z)
    (m : ℕ) : IsHypercyclic T ((⇑T)^[m] z) := by
  refine (hz.dense_tail m).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  refine ⟨n - m, ?_⟩
  change (⇑T)^[n - m] ((⇑T)^[m] z) = _
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn]

/-- If there is a hypercyclic vector, the hypercyclic vectors are dense. -/
theorem IsHypercyclic.dense_setOf [Nontrivial X] {T : X →L[ℂ] X} {z : X} (hz : IsHypercyclic T z) :
    Dense {x : X | IsHypercyclic T x} :=
  Dense.mono (by rintro _ ⟨m, rfl⟩; exact hz.iterate m) hz

/-- If there is a hypercyclic vector, the hypercyclic vectors form a residual set. -/
theorem IsHypercyclic.eventually_residual [Nontrivial X] {T : X →L[ℂ] X} {z : X}
    (hz : IsHypercyclic T z) : ∀ᶠ x in residual X, IsHypercyclic T x := by
  have := hz.separableSpace
  have := UniformSpace.secondCountable_of_separable X
  refine eventually_residual_dense_orbit T.continuous fun V hV hne => hz.dense_setOf.mono fun x hx => ?_
  obtain ⟨n, -, hn⟩ := IsHypercyclic.exists_ge_mem hx 0 hV hne
  exact Set.mem_iUnion.2 ⟨n, hn⟩

/-! ## Step 2: from the witnesses to a transitivity condition with polynomials -/

/-- The vectors `p(T)x` of a cyclic vector `x` meet every nonempty open set. -/
theorem IsCyclic.exists_aeval_mem {T : X →L[ℂ] X} {x : X} (hx : IsCyclic T x) {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ a : ℂ[X], aeval T a x ∈ U := by
  obtain ⟨y, hyU, hy⟩ := Dense.inter_open_nonempty hx U hU hne
  suffices h : ∃ a : ℂ[X], aeval T a x = y by
    obtain ⟨a, rfl⟩ := h
    exact ⟨a, hyU⟩
  refine Submodule.span_induction (p := fun y _ => ∃ a : ℂ[X], aeval T a x = y) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨n, rfl⟩
    exact ⟨Polynomial.X ^ n, by rw [map_pow, aeval_X, ← iterate_eq_pow]⟩
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp⟩
  · rintro c _ _ ⟨a, rfl⟩
    exact ⟨c • a, by simp⟩

/-- Step 2: for nonempty open `U`, `V` and an open `W ∋ 0` there is a polynomial `p` such that `p(T)U`
meets `W` and `p(T)W` meets `V`. -/
theorem exists_poly_of_witness {T : X →L[ℂ] X} {x₀ : X} (hx₀ : IsCyclic T x₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (p : ℂ[X]) (w : X),
      ‖aeval T p x₀‖ < ε ∧ ‖w‖ < ε ∧ ‖aeval T p w - x₀‖ < ε)
    {U V W : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty)
    (hW : IsOpen W) (hW0 : (0 : X) ∈ W) :
    ∃ p : ℂ[X], (∃ x ∈ U, aeval T p x ∈ W) ∧ ∃ w ∈ W, aeval T p w ∈ V := by
  obtain ⟨a, ha⟩ := hx₀.exists_aeval_mem hU hUne
  obtain ⟨b, hb⟩ := hx₀.exists_aeval_mem hV hVne
  have hcomm : ∀ (p q : ℂ[X]) (y : X), aeval T p (aeval T q y) = aeval T q (aeval T p y) :=
    fun p q y => DFunLike.congr_fun ((Commute.all p q).map (aeval T)) y
  -- the three smallness conditions, as neighborhoods
  have h1 : ∀ᶠ y in 𝓝 (0 : X), aeval T a y ∈ W :=
    (aeval T a).continuous.continuousAt.eventually_mem (hW.mem_nhds (by simpa using hW0))
  have h2 : ∀ᶠ y in 𝓝 (0 : X), aeval T b y ∈ W :=
    (aeval T b).continuous.continuousAt.eventually_mem (hW.mem_nhds (by simpa using hW0))
  have h3 : ∀ᶠ y in 𝓝 x₀, aeval T b y ∈ V :=
    (aeval T b).continuous.continuousAt.eventually_mem (hV.mem_nhds hb)
  obtain ⟨ε₁, hε₁, h12⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  obtain ⟨ε₂, hε₂, h3⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨p, w, hp, hw, hpw⟩ := h (min ε₁ ε₂) (lt_min hε₁ hε₂)
  refine ⟨p, ⟨aeval T a x₀, ha, ?_⟩, aeval T b w, ?_, ?_⟩
  · rw [hcomm]
    exact (h12 (by simpa using hp.trans_le (min_le_left _ _))).1
  · exact (h12 (by simpa using hw.trans_le (min_le_left _ _))).2
  · rw [hcomm]
    exact h3 (by simpa [dist_eq_norm] using hpw.trans_le (min_le_right _ _))

/-! ## Step 3: from polynomials to powers -/

/-- Step 3, the argument of [Grivaux 2005, Proposition 4.1, (iv) ⇒ (i)]: if `p(T)U` meets `W` and `p(T)W`
meets `V`, then `TⁿU` meets `W` and `TⁿW` meets `V` for some `n ≥ N`. -/
theorem IsHypercyclic.exists_pow_of_poly [Nontrivial X] {T : X →L[ℂ] X} {z : X}
    (hz : IsHypercyclic T z) {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    {p : ℂ[X]} (hUW : ∃ x ∈ U, aeval T p x ∈ W) (hWV : ∃ w ∈ W, aeval T p w ∈ V) (N : ℕ) :
    ∃ n, N ≤ n ∧ (∃ x ∈ U, (⇑T)^[n] x ∈ W) ∧ ∃ w ∈ W, (⇑T)^[n] w ∈ V := by
  obtain ⟨x, ⟨hxU, hxW⟩, hx⟩ := hz.dense_setOf.inter_open_nonempty (U ∩ aeval T p ⁻¹' W)
    (hU.inter (hW.preimage (aeval T p).continuous)) hUW
  obtain ⟨n, hn, hnW, hnV⟩ := IsHypercyclic.exists_ge_mem hx N
    (hW.inter (hV.preimage (aeval T p).continuous)) hWV
  refine ⟨n, hn, ⟨x, hxU, hnW⟩, aeval T p x, hxW, ?_⟩
  rw [← aeval_iterate_comm]
  exact hnV

/-! ## Step 4: the Hypercyclicity Criterion -/

/-- **[Grivaux 2019, Proposition 4.2].** Let `T` be a hypercyclic operator on a complex Banach space and let
`x₀` be a cyclic vector for `T`. If for every `ε > 0` there are a polynomial `p` and a vector `w` with
`‖p(T)x₀‖ < ε`, `‖w‖ < ε` and `‖p(T)w - x₀‖ < ε`, then `T` satisfies the Hypercyclicity Criterion. -/
theorem satisfiesHC_of_witness [CompleteSpace X] [Nontrivial X] {T : X →L[ℂ] X} {z x₀ : X}
    (hz : IsHypercyclic T z) (hx₀ : IsCyclic T x₀)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (p : ℂ[X]) (w : X),
      ‖aeval T p x₀‖ < ε ∧ ‖w‖ < ε ∧ ‖aeval T p w - x₀‖ < ε) :
    SatisfiesHC T := by
  -- the open dense sets `G_k`
  have hG : ∀ k : ℕ, ∀ᶠ x in residual X, ∃ n, k ≤ n ∧ ∃ u : X, ‖(⇑T)^[n] x‖ < 1 / ((k : ℝ) + 1) ∧
      ‖u‖ < 1 / ((k : ℝ) + 1) ∧ ‖(⇑T)^[n] u - x‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    refine residual_of_dense_open ?_ ?_
    · simp only [Set.ofPred_exists, Set.ofPred_and]
      refine isOpen_iUnion fun n => isOpen_const.inter (isOpen_iUnion fun u => ?_)
      exact (isOpen_lt (T.continuous.iterate n).norm continuous_const).inter
        (isOpen_const.inter (isOpen_lt (continuous_const.sub continuous_id).norm continuous_const))
    · refine Metric.dense_iff.2 fun y r hr => ?_
      set s := min r (δ / 2)
      have hs : 0 < s := lt_min hr (half_pos hδ)
      have hyne : (Metric.ball y s).Nonempty := ⟨y, Metric.mem_ball_self hs⟩
      obtain ⟨p, hp1, hp2⟩ := exists_poly_of_witness hx₀ h (U := Metric.ball y s)
        (V := Metric.ball y s) (W := Metric.ball 0 δ) Metric.isOpen_ball hyne Metric.isOpen_ball hyne
        Metric.isOpen_ball (Metric.mem_ball_self hδ)
      obtain ⟨n, hn, ⟨x, hx, hTx⟩, u, hu, hTu⟩ := hz.exists_pow_of_poly Metric.isOpen_ball
        Metric.isOpen_ball Metric.isOpen_ball hp1 hp2 k
      refine ⟨x, Metric.ball_subset_ball (min_le_left _ _) hx, n, hn, u, by simpa using hTx,
        by simpa using hu, ?_⟩
      rw [← dist_eq_norm]
      calc dist ((⇑T)^[n] u) x ≤ dist ((⇑T)^[n] u) y + dist x y := dist_triangle_right _ _ _
        _ < s + s := add_lt_add hTu hx
        _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ = δ := add_halves δ
  -- a hypercyclic vector in all of them
  obtain ⟨x, hx, hxG⟩ : ∃ x, IsHypercyclic T x ∧ _ :=
    (dense_of_mem_residual (hz.eventually_residual.and (eventually_countable_forall.2 hG))).nonempty
  choose n hn u hTx hu hTu using hxG
  obtain ⟨φ, hφ, hnφ⟩ := strictMono_subseq_of_id_le hn
  have hlim : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hTx' : Tendsto (fun k => (⇑T)^[n (φ k)] x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hTx (φ k)).le) hlim
  have hu' : Tendsto (fun k => u (φ k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hu (φ k)).le) hlim
  have hTu' : Tendsto (fun k => (⇑T)^[n (φ k)] (u (φ k))) atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hTu (φ k)).le) hlim)
  -- apply `T^m` to the three limits
  have hm : ∀ (m : ℕ) {v : ℕ → X} {y : X}, Tendsto v atTop (𝓝 y) →
      Tendsto (fun k => (⇑T)^[m] (v k)) atTop (𝓝 ((⇑T)^[m] y)) :=
    fun m _ y hv => ((T.continuous.iterate m).tendsto y).comp hv
  have hT0 : ∀ m : ℕ, (⇑T)^[m] 0 = 0 := fun m => by rw [iterate_eq_pow, map_zero]
  let orb : ℕ → X := fun m => (⇑T)^[m] x
  refine ⟨fun k => n (φ k), Set.range orb, Set.range orb,
    fun k y => (⇑T)^[Function.invFun orb y] (u (φ k)), hnφ, hx, hx, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    simpa only [orb, iterate_add_apply_comm T m, hT0] using hm m hTx'
  · intro y _
    simpa only [hT0] using hm (Function.invFun orb y) hu'
  · intro y hy
    have hy' : (⇑T)^[Function.invFun orb y] x = y := Function.invFun_eq hy
    simpa only [iterate_add_apply_comm T (Function.invFun orb y), hy'] using
      hm (Function.invFun orb y) hTu'

/-! ## Step 5: `T ⊕ T` is hypercyclic -/

/-- If a hypercyclic operator `T` on a complex Banach space satisfies the Hypercyclicity Criterion, then
`T ⊕ T` is hypercyclic. This is the direction of [Bès–Peris 1999, Theorem 2.3] that the paper uses. -/
theorem exists_isHypercyclic_prodMap [CompleteSpace X] {T : X →L[ℂ] X} {z : X}
    (hz : IsHypercyclic T z) (h : SatisfiesHC T) :
    ∃ v : X × X, IsHypercyclic (T.prodMap T) v := by
  have := hz.separableSpace
  have := UniformSpace.secondCountable_of_separable X
  refine (dense_of_mem_residual (eventually_residual_dense_orbit (T.prodMap T).continuous
    fun V hV hVne => dense_iff_inter_open.2 fun U hU hUne => ?_)).nonempty
  obtain ⟨n, _, ⟨v, hv, rfl⟩, hnv⟩ := weaklyMixing_of_HC T h U V hU hV hUne hVne
  exact ⟨v, hv, Set.mem_iUnion.2 ⟨n, hnv⟩⟩

end InvSubset
