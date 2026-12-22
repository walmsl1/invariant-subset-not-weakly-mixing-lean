/-
InvSubset/IH/Tower/Hypercyclic.lean — Theorem 3.5(c), and Theorem 3.5(d) from
Theorem 3.5(b), `TowerCyclicity`.

Paper labels: `thm:towers` (Theorem 3.5), `eq:tw-conv` (3.5), `eq:tw-convnorm` (3.6),
`eq:tw-transfer` (3.3), `eq:tw-norm` (3.4), `eq:tw-strong` (3.12), `prop:cyclic` (Proposition 3.7),
`def:tower` (Definition 3.3).

Paper (`sec_towers.tex`), Theorem 3.5:

  "(c) If n ≡ 2 (mod 3) and E_n = f(T)^{c_n} − q_n(T), then
     (3.5)  max{‖E_nι_n‖, ‖E_n^*ι_n‖} ≤ (1+|q_n|₁)η̃_n,
     (3.6)  ‖f(T)^{c_n}‖ ≤ max{‖q_n(T)‖, 2|q_n|₁, 2} + |q_n|₁ + 2.
   (d) Suppose that every q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0 equals q_n for infinitely many n. Then every nonzero
   vector of ℓ² is hypercyclic for f(T) and for f(T)^*."

  Proof of (d): "Fix q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0 […]
     (3.12)  f(T)^{c_{n_j}} → q(T) in the strong-* topology as j → ∞.
   Now let x ∈ ℓ² be nonzero, and let O and O_* be the closures of the orbits 𝒪_{f(T)}(x) and 𝒪_{f(T)^*}(x). By
   (3.12), q(T)x ∈ O and q(T)^*x ∈ O_* for every q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0. Every polynomial p of degree at
   most k is a limit, in the norm |·|₁, of polynomials q ∈ (ℚ+iℚ)[z] of degree at most k with q(1) ≠ 0 […].
   As O and O_* are closed, it follows that p(T)x ∈ O and p(T)^*x ∈ O_* for every polynomial p. By
   Proposition 3.7, x is cyclic for T and for T^*; and the operators p(T)^*, p ∈ ℂ[z], are the polynomials in T^*.
   Hence O = O_* = ℓ²."

Lean:
* `ConvData.max_norm_E_le`, `ConvData.norm_aeval_fPoly_pow_le`: Theorem 3.5(c), that is, (3.5) and (3.6);
* `exists_mem_QiTargets_near`: the density of the targets, in the norm `|·|₁`;
* `mem_closure_orbit_of_approx`: `q(T)x ∈ O`, in place of the statement (3.12) (DEVIATIONS IH2.5);
* `isCyclic_adjoint`: cyclicity for `T^*` from cyclicity for `T`, the last sentence of Proposition 3.7;
* `ConvData.hypercyclic_of_cyclic`: Theorem 3.5(d) from "every nonzero vector is cyclic for `T`";
* `ConvData.hypercyclic`: Theorem 3.5(d) from `TowerCyclicity`, which is Theorem 3.5(b) and is proved in
  `InvSubset/IH/Cyclic/Cyclic.lean` (`towerCyclicity`).
-/
import InvSubset.IH.Tower.Limit
import InvSubset.Dynamics.Criterion

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Theorem 3.5(c) -/

/-- The three-term estimate in the proof of (3.5): if `F` transfers to `A` at the level `n+1`, `A` agrees
with `B` on `V_nK_n`, and `Q` transfers to `B` at the level `n`, then `F` and `Q` agree on `ι_nK_n`, up to
the sum of the three errors. -/
theorem norm_sub_comp_iota_le {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} (hι : IsTowerEmbedding 𝔗 ι)
    {n : ℕ} {F Q : L2 →L[ℂ] L2} {A : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1)} {B : 𝔗.K n →L[ℂ] 𝔗.K n}
    {a b c : ℝ}
    (ha : ‖F ∘L (ι (n + 1)).toContinuousLinearMap - (ι (n + 1)).toContinuousLinearMap ∘L A‖ ≤ a)
    (hb : ‖A ∘L (𝔗.V n).toContinuousLinearMap - (𝔗.V n).toContinuousLinearMap ∘L B‖ ≤ b)
    (hc : ‖Q ∘L (ι n).toContinuousLinearMap - (ι n).toContinuousLinearMap ∘L B‖ ≤ c) :
    ‖(F - Q) ∘L (ι n).toContinuousLinearMap‖ ≤ a + b + c := by
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  have hc0 := (norm_nonneg _).trans hc
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : ‖F (ι (n + 1) (𝔗.V n v)) - ι (n + 1) (A (𝔗.V n v))‖ ≤ a * ‖v‖ := by
    have := ContinuousLinearMap.le_of_opNorm_le _ ha (𝔗.V n v)
    rwa [LinearIsometry.norm_map] at this
  have h2 : ‖ι (n + 1) (A (𝔗.V n v)) - ι (n + 1) (𝔗.V n (B v))‖ ≤ b * ‖v‖ := by
    rw [← map_sub, LinearIsometry.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le _ hb v
  have h3 : ‖Q (ι n v) - ι n (B v)‖ ≤ c * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le _ hc v
  rw [hι.1] at h1 h2
  have h4 : ((F - Q) ∘L (ι n).toContinuousLinearMap) v =
      (F (ι n v) - ι (n + 1) (A (𝔗.V n v))) + (ι (n + 1) (A (𝔗.V n v)) - ι n (B v)) -
        (Q (ι n v) - ι n (B v)) := by
    show F (ι n v) - Q (ι n v) = _
    abel
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (F (ι n v) - ι (n + 1) (A (𝔗.V n v)))
    (ι (n + 1) (A (𝔗.V n v)) - ι n (B v))
  linarith

namespace ConvData

variable {α : ℝ} {𝔗 : HTower} (𝔠 : ConvData α 𝔗) {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- The operator `E_n = f(T)^{c_n} − q_n(T)` of Theorem 3.5(c). -/
def E (T : L2 →L[ℂ] L2) (n : ℕ) : L2 →L[ℂ] L2 :=
  aeval T (fPoly α ^ 𝔠.c n) - aeval T (𝔠.q n)

/-- `deg f^{c_n} ≤ d_{n+1}` at a conversion level. -/
lemma natDegree_fPoly_pow_le (hα0 : 0 < α) {n : ℕ} (hn : n % 3 = 2) :
    (fPoly α ^ 𝔠.c n).natDegree ≤ 𝔗.d (n + 1) := by
  rw [natDegree_fPoly_pow hα0.ne']; exact 𝔠.c_le n hn

/-- **Theorem 3.5(c), (3.5)**: `max{‖E_nι_n‖, ‖E_n^*ι_n‖} ≤ (1+|q_n|₁)η̃_n` for `n ≡ 2 (mod 3)`. -/
theorem max_norm_E_le (hα0 : 0 < α) (hα1 : α < 1 / 2) (hι : IsTowerEmbedding 𝔗 ι)
    (hT : IsLimitOp 𝔗 ι T) {n : ℕ} (hn : n % 3 = 2) :
    max ‖𝔠.E T n ∘L (ι n).toContinuousLinearMap‖
        ‖ContinuousLinearMap.adjoint (𝔠.E T n) ∘L (ι n).toContinuousLinearMap‖ ≤
      (1 + l1 (𝔠.q n)) * 𝔗.etaTail n := by
  have hl : l1 (fPoly α ^ 𝔠.c n) = 1 := l1_fPoly_pow hα0.le (by linarith) _
  have hd := 𝔠.natDegree_fPoly_pow_le hα0 hn
  have hsum : 𝔗.etaTail (n + 1) * l1 (fPoly α ^ 𝔠.c n) + 𝔗.η (n + 1) +
      𝔗.etaTail n * l1 (𝔠.q n) = (1 + l1 (𝔠.q n)) * 𝔗.etaTail n := by
    rw [hl, 𝔗.etaTail_eq n]; ring
  refine max_le ?_ ?_
  · exact (norm_sub_comp_iota_le hι (hT.transfer hι hd) (𝔠.H6_fwd n hn)
      (hT.transfer hι (𝔠.deg_q n hn).le)).trans_eq hsum
  · rw [E, map_sub]
    exact (norm_sub_comp_iota_le hι (hT.transfer_adjoint hι hd) (𝔠.H6_adj n hn)
      (hT.transfer_adjoint hι (𝔠.deg_q n hn).le)).trans_eq hsum

/-- **Theorem 3.5(c), (3.6)**: `‖f(T)^{c_n}‖ ≤ max{‖q_n(T)‖, 2|q_n|₁, 2} + |q_n|₁ + 2` for
`n ≡ 2 (mod 3)`. -/
theorem norm_aeval_fPoly_pow_le (hα0 : 0 < α) (hα1 : α < 1 / 2) (hι : IsTowerEmbedding 𝔗 ι)
    (hT : IsLimitOp 𝔗 ι T) {n : ℕ} (hn : n % 3 = 2) :
    ‖aeval T (fPoly α ^ 𝔠.c n)‖ ≤
      max ‖aeval T (𝔠.q n)‖ (max (2 * l1 (𝔠.q n)) 2) + l1 (𝔠.q n) + 2 := by
  have hl : l1 (fPoly α ^ 𝔠.c n) = 1 := l1_fPoly_pow hα0.le (by linarith) _
  have hL := Grid.l1_nonneg (𝔠.q n)
  -- `‖q_n(T_n)‖ ≤ ‖q_n(T)‖ + η̃_n|q_n|₁`
  have h1 : ‖aeval (𝔗.T n) (𝔠.q n)‖ ≤ ‖aeval T (𝔠.q n)‖ + 𝔗.etaTail n * l1 (𝔠.q n) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg (norm_nonneg _) (mul_nonneg (𝔗.etaTail_nonneg n) hL)) fun v => ?_
    have h2 : ‖aeval T (𝔠.q n) (ι n v) - ι n (aeval (𝔗.T n) (𝔠.q n) v)‖ ≤ _ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hT.transfer hι (𝔠.deg_q n hn).le) v
    have h3 := (aeval T (𝔠.q n)).le_opNorm (ι n v)
    rw [LinearIsometry.norm_map] at h3
    have h4 := norm_le_norm_add_norm_sub (aeval T (𝔠.q n) (ι n v)) (ι n (aeval (𝔗.T n) (𝔠.q n) v))
    rw [LinearIsometry.norm_map] at h4
    linarith
  have h2 := 𝔠.H6_norm n hn
  have h3 := hT.norm_aeval_le hι (𝔠.natDegree_fPoly_pow_le hα0 hn)
  rw [hl, mul_one, mul_one] at h3
  set M := max ‖aeval T (𝔠.q n)‖ (max (2 * l1 (𝔠.q n)) 2) with hM
  have hM1 : ‖aeval T (𝔠.q n)‖ ≤ M := le_max_left _ _
  have hM2 : 2 * l1 (𝔠.q n) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hη := 𝔗.η_pos n
  have he := 𝔗.etaTail_eq n
  have he1 := 𝔗.etaTail_le_one n
  have h4 : max ‖aeval (𝔗.T n) (𝔠.q n)‖ ((1 + 𝔗.τ n) * l1 (𝔠.q n)) ≤ M + l1 (𝔠.q n) := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith [𝔗.τ_le_one n]
  have h5 : max ‖aeval (𝔗.T (n + 1)) (fPoly α ^ 𝔠.c n)‖ (1 + 𝔗.τ (n + 1)) ≤
      M + l1 (𝔠.q n) + 𝔗.η (n + 1) :=
    max_le (by linarith) (by linarith [𝔗.τ_le_one (n + 1)])
  linarith

end ConvData

/-! ### Passage to `T^*` -/

section Cyclic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If every nonzero vector is cyclic for `T`, then every nonzero vector is cyclic for `T^*`: "the
orthogonal complement of a closed `T^*`-invariant subspace is `T`-invariant". -/
theorem isCyclic_adjoint {T : H →L[ℂ] H} (hcyc : ∀ x : H, x ≠ 0 → IsCyclic T x) {x : H}
    (hx : x ≠ 0) : IsCyclic (ContinuousLinearMap.adjoint T) x := by
  set M : Submodule ℂ H :=
    Submodule.span ℂ (Set.range fun n : ℕ => (⇑(ContinuousLinearMap.adjoint T))^[n] x) with hM
  have hxM : x ∈ M := Submodule.subset_span ⟨0, rfl⟩
  have hinv : ∀ y ∈ M, ContinuousLinearMap.adjoint T y ∈ M := by
    intro y hy
    have : M ≤ M.comap (ContinuousLinearMap.adjoint T).toLinearMap := by
      conv_lhs => rw [hM]
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact Submodule.subset_span ⟨n + 1, Function.iterate_succ_apply' _ n x⟩
    exact this hy
  -- `Mᗮ` is `T`-invariant
  have hperp : ∀ y ∈ Mᗮ, T y ∈ Mᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal] at hy ⊢
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hy _ (hinv u hu)
  show Dense (M : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  by_contra hy0
  have hsub : Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] y) ≤ Mᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show (⇑T)^[n] y ∈ Mᗮ
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hperp _ ih
  have hxp : x ∈ Mᗮ :=
    closure_minimal (fun z hz => hsub hz) (Submodule.isClosed_orthogonal M) (hcyc y hy0 x)
  exact hx (inner_self_eq_zero.1 ((Submodule.mem_orthogonal M x).1 hxp x hxM))

end Cyclic

/-! ### Density of the targets -/

/-- `ℚ + iℚ` is dense in `ℂ`. -/
lemma dense_gaussian : DenseRange fun x : ℚ × ℚ => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
  have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h2 : Function.Surjective fun y : ℝ × ℝ => (y.1 : ℂ) + (y.2 : ℂ) * Complex.I :=
    fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have h3 := h2.denseRange.comp h1 (by fun_prop)
  convert h3 using 1
  ext x
  simp

/-- `q ↦ conjPoly q` maps the set of targets into itself. -/
lemma conjPoly_mem_QiTargets {q : ℂ[X]} (hq : q ∈ QiTargets) : conjPoly q ∈ QiTargets := by
  obtain ⟨⟨a, b, rfl⟩, h1⟩ := hq
  refine ⟨⟨a, -b, ?_⟩, ?_⟩
  · have hc : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := RingHom.ext_rat _ _
    simp [conjPoly, Polynomial.map_map, hc]
  · rw [conjPoly, eval_map, eval₂_at_one]
    exact (_root_.map_ne_zero _).2 h1

/-- "Every polynomial `p` of degree at most `k` is a limit, in the norm `|·|₁`, of polynomials
`q ∈ (ℚ+iℚ)[z]` of degree at most `k` with `q(1) ≠ 0`: approximate the coefficients of `p` by numbers in
`ℚ+iℚ`, and then, if the value at `1` vanishes, change the constant coefficient by a small rational
number." -/
theorem exists_mem_QiTargets_near (p : ℂ[X]) {i : ℕ} (hp : p.natDegree ≤ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ q ∈ QiTargets, q.natDegree ≤ i ∧ l1 (q - p) < ε := by
  have hδ : 0 < ε / (2 * (i + 1)) := by positivity
  choose x hx using fun j : ℕ => Metric.denseRange_iff.1 dense_gaussian (p.coeff j) _ hδ
  set a : ℚ[X] := ∑ j ∈ Finset.range (i + 1), monomial j (x j).1 with ha
  set b : ℚ[X] := ∑ j ∈ Finset.range (i + 1), monomial j (x j).2 with hb
  set q₀ : ℂ[X] := a.map (algebraMap ℚ ℂ) + C Complex.I * b.map (algebraMap ℚ ℂ) with hq₀
  have hcoeff : ∀ j, q₀.coeff j =
      if j < i + 1 then ((x j).1 : ℂ) + ((x j).2 : ℂ) * Complex.I else 0 := by
    intro j
    rw [hq₀, coeff_add, coeff_C_mul, coeff_map, coeff_map, ha, hb, finsetSum_coeff,
      finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs <;> simp [mul_comm]
  have hdeg : q₀.natDegree ≤ i := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, ite_eq_right (by omega)]
  have hl : l1 (q₀ - p) < ε / 2 := by
    rw [Gadget.l1_eq_sum_range_of_lt (N := i + 1) _
      (((natDegree_sub_le _ _).trans (max_le hdeg hp)).trans_lt (Nat.lt_succ_self i))]
    calc ∑ j ∈ Finset.range (i + 1), ‖(q₀ - p).coeff j‖
        < ∑ _j ∈ Finset.range (i + 1), ε / (2 * (i + 1)) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ fun j hj => ?_
          rw [coeff_sub, hcoeff, ite_eq_left (Finset.mem_range.1 hj), ← dist_eq_norm, dist_comm]
          exact hx j
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  by_cases h1 : q₀.eval 1 = 0
  · obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (half_pos hε)
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    refine ⟨q₀ + C (r : ℂ), ⟨⟨a + C r, b, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [hq₀, Polynomial.map_add, map_C]
      simp only [eq_ratCast]
      ring
    · rw [eval_add, h1, zero_add, eval_C]
      exact_mod_cast hr0'.ne'
    · exact (natDegree_add_le _ _).trans (max_le hdeg (by simp))
    · have h2 : l1 (C (r : ℂ)) = r := by
        have := Gadget.l1_C_mul_X_pow (r : ℂ) 0
        rw [pow_zero, mul_one] at this
        rw [this, Complex.norm_ratCast, abs_of_pos hr0']
      calc l1 (q₀ + C (r : ℂ) - p) = l1 ((q₀ - p) + C (r : ℂ)) := by congr 1; ring
        _ ≤ l1 (q₀ - p) + r := (Gadget.l1_add_le _ _).trans_eq (by rw [h2])
        _ < ε := by linarith
  · exact ⟨q₀, ⟨⟨a, b, rfl⟩, h1⟩, hdeg, hl.trans (by linarith)⟩

section Targets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If a closed set `O` contains `q(S)x` for every target `q`, then it contains `p(S)x` for every polynomial
`p`, by `‖q(S) − p(S)‖ ≤ |q−p|₁ max{1, ‖S‖}^i`. -/
theorem aeval_mem_of_targets {S : H →L[ℂ] H} {x : H} {O : Set H} (hO : IsClosed O)
    (h : ∀ q ∈ QiTargets, aeval S q x ∈ O) (p : ℂ[X]) : aeval S p x ∈ O := by
  rw [← hO.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set M : ℝ := max 1 ‖S‖ ^ p.natDegree with hM
  have hM0 : 0 < M := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  obtain ⟨q, hq, hdeg, hl⟩ := exists_mem_QiTargets_near p le_rfl
    (show 0 < ε / (M * (‖x‖ + 1)) by positivity)
  refine ⟨_, h q hq, ?_⟩
  have h1 : ‖aeval S (q - p)‖ ≤ l1 (q - p) * M :=
    norm_aeval_le_l1_mul_max S ((natDegree_sub_le _ _).trans (max_le hdeg le_rfl))
  rw [dist_comm, dist_eq_norm]
  calc ‖aeval S q x - aeval S p x‖ = ‖aeval S (q - p) x‖ := by rw [map_sub]; rfl
    _ ≤ l1 (q - p) * M * ‖x‖ := ContinuousLinearMap.le_of_opNorm_le _ h1 x
    _ ≤ l1 (q - p) * M * (‖x‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Grid.l1_nonneg _) hM0.le)
    _ < ε / (M * (‖x‖ + 1)) * M * (‖x‖ + 1) := by gcongr
    _ = ε := by field_simp

/-- If `x` is cyclic for `S`, and the closure of the orbit of `x` under `R` contains `p(S)x` for every
polynomial `p`, then `x` is hypercyclic for `R`. -/
theorem isHypercyclic_of_aeval_mem {S R : H →L[ℂ] H} {x : H} (hcyc : IsCyclic S x)
    (h : ∀ p : ℂ[X], aeval S p x ∈ closure (Set.range fun n : ℕ => (⇑R)^[n] x)) :
    IsHypercyclic R x := by
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range fun n : ℕ => (⇑S)^[n] x),
      ∃ p : ℂ[X], aeval S p x = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      exact ⟨X ^ n, by rw [map_pow, aeval_X]; exact (congrFun (iterate_eq_pow S n) x).symm⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := hz
      exact ⟨p + q, by simp⟩
    | smul a y _ hy =>
      obtain ⟨p, rfl⟩ := hy
      exact ⟨a • p, by simp⟩
  intro y
  refine closure_minimal (fun z hz => ?_) isClosed_closure (hcyc y)
  obtain ⟨p, rfl⟩ := hspan z hz
  exact h p

end Targets

/-! ### Approximation on a dense set of levels -/

section Approx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]

/-- Let `ι_n : K_n → H` be isometries with increasing ranges whose union is dense. If at arbitrarily
high levels `n` some power `S^c`, of norm `≤ M`, satisfies `‖(S^c − Q)ι_n‖ ≤ ε`, then `Qx` lies in the
closure of the orbit of `x` under `S`, for every `x`. -/
theorem mem_closure_orbit_of_approx (ι : ∀ n, K n →ₗᵢ[ℂ] H)
    (hlift : ∀ {m n : ℕ}, m ≤ n → ∀ u : K m, ∃ u' : K n, ι n u' = ι m u)
    (hdense : Dense (⋃ n, Set.range (ι n))) (S Q : H →L[ℂ] H) {M : ℝ}
    (happ : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ n, N ≤ n ∧ ∃ c : ℕ, ‖S ^ c‖ ≤ M ∧
      ∀ v : K n, ‖(S ^ c - Q) (ι n v)‖ ≤ ε * ‖v‖) (x : H) :
    Q x ∈ closure (Set.range fun n : ℕ => (⇑S)^[n] x) := by
  have hM : 0 ≤ M := by
    obtain ⟨_, _, c, hc, _⟩ := happ 0 1 one_pos
    exact (norm_nonneg _).trans hc
  rw [Metric.mem_closure_iff]
  intro ε hε
  set B : ℝ := M + ‖Q‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hdense x) (ε / (2 * B)) (by positivity)
  obtain ⟨m, u, rfl⟩ := Set.mem_iUnion.1 hy
  obtain ⟨n, hmn, c, hc, hv⟩ := happ m (ε / (2 * (‖u‖ + 1))) (by positivity)
  obtain ⟨u', hu'⟩ := hlift hmn u
  have hnu : ‖u'‖ = ‖u‖ := by rw [← (ι n).norm_map u', hu', (ι m).norm_map]
  refine ⟨_, ⟨c, rfl⟩, ?_⟩
  show dist (Q x) ((⇑S)^[c] x) < ε
  rw [iterate_eq_pow, dist_comm, dist_eq_norm]
  rw [dist_eq_norm] at hxy
  have h1 : (S ^ c) x - Q x = (S ^ c - Q) (x - ι m u) + (S ^ c - Q) (ι n u') := by
    rw [← map_add, hu', sub_add_cancel]; rfl
  have h2 : ‖(S ^ c - Q) (x - ι m u)‖ ≤ ε / 2 := by
    calc ‖(S ^ c - Q) (x - ι m u)‖ ≤ ‖S ^ c - Q‖ * ‖x - ι m u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * (ε / (2 * B)) := by
          refine mul_le_mul ?_ hxy.le (norm_nonneg _) hB0.le
          have := norm_sub_le (S ^ c) Q
          linarith
      _ = ε / 2 := by field_simp
  have h3 : ‖(S ^ c - Q) (ι n u')‖ < ε / 2 := by
    refine (hv u').trans_lt ?_
    rw [hnu, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg u]
  rw [h1]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Approx

/-! ### Theorem 3.5(d) -/

namespace ConvData

variable {α : ℝ} {𝔗 : HTower} (𝔠 : ConvData α 𝔗) {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- Theorem 3.5(d), first paragraph of the proof: if `q = q_n` for infinitely many `n ≡ 2 (mod 3)`, then
`q(T)x` lies in the closure of the orbit of `x` under `f(T)`, and `q(T)^*x` in that under `f(T)^*`. -/
theorem aeval_mem_closure_orbit (hα0 : 0 < α) (hα1 : α < 1 / 2) (hι : IsTowerEmbedding 𝔗 ι)
    (hT : IsLimitOp 𝔗 ι T) {q : ℂ[X]} (hq : {n | n % 3 = 2 ∧ 𝔠.q n = q}.Infinite) (x : L2) :
    aeval T q x ∈ closure (Set.range fun n : ℕ => (⇑(aeval T (fPoly α)))^[n] x) ∧
    ContinuousLinearMap.adjoint (aeval T q) x ∈
      closure (Set.range fun n : ℕ => (⇑(ContinuousLinearMap.adjoint (aeval T (fPoly α))))^[n] x) := by
  have hlift : ∀ {m n : ℕ}, m ≤ n → ∀ u : 𝔗.K m, ∃ u' : 𝔗.K n, ι n u' = ι m u :=
    fun hmn u => ⟨𝔗.Vmn hmn u, hι.iota_Vmn hmn u⟩
  -- the levels with `q_n = q` and `(1+|q|₁)η̃_n ≤ ε`
  have hlev : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ n, N ≤ n ∧ n % 3 = 2 ∧ 𝔠.q n = q ∧ (1 + l1 q) * 𝔗.etaTail n ≤ ε := by
    intro N ε hε
    have h0 : Tendsto (fun n => (1 + l1 q) * 𝔗.etaTail n) atTop (𝓝 0) := by
      simpa using 𝔗.tendsto_etaTail.const_mul (1 + l1 q)
    obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((Nat.frequently_atTop_iff_infinite.2 hq).and_eventually
      ((eventually_ge_atTop N).and (h0.eventually_le_const hε))).exists
    exact ⟨n, h3, h1, h2, h4⟩
  constructor
  · refine mem_closure_orbit_of_approx ι hlift hι.dense_iUnion (aeval T (fPoly α)) (aeval T q)
      (M := max ‖aeval T q‖ (max (2 * l1 q) 2) + l1 q + 2) (fun N ε hε => ?_) x
    obtain ⟨n, hn, hn3, rfl, hle⟩ := hlev N ε hε
    refine ⟨n, hn, 𝔠.c n, ?_, fun v => ?_⟩
    · rw [← map_pow]; exact 𝔠.norm_aeval_fPoly_pow_le hα0 hα1 hι hT hn3
    · rw [← map_pow]
      exact ContinuousLinearMap.le_of_opNorm_le _
        (((le_max_left _ _).trans (𝔠.max_norm_E_le hα0 hα1 hι hT hn3)).trans hle) v
  · refine mem_closure_orbit_of_approx ι hlift hι.dense_iUnion
      (ContinuousLinearMap.adjoint (aeval T (fPoly α))) (ContinuousLinearMap.adjoint (aeval T q))
      (M := max ‖aeval T q‖ (max (2 * l1 q) 2) + l1 q + 2) (fun N ε hε => ?_) x
    obtain ⟨n, hn, hn3, rfl, hle⟩ := hlev N ε hε
    refine ⟨n, hn, 𝔠.c n, ?_, fun v => ?_⟩
    · rw [← adjoint_pow, ← map_pow, LinearIsometryEquiv.norm_map]
      exact 𝔠.norm_aeval_fPoly_pow_le hα0 hα1 hι hT hn3
    · rw [← adjoint_pow, ← map_pow, ← map_sub]
      exact ContinuousLinearMap.le_of_opNorm_le _
        (((le_max_right _ _).trans (𝔠.max_norm_E_le hα0 hα1 hι hT hn3)).trans hle) v

/-- **Theorem 3.5(d)**, from the cyclicity of every nonzero vector for `T`. If every `q ∈ (ℚ+iℚ)[z]` with
`q(1) ≠ 0` equals `q_n` for infinitely many `n ≡ 2 (mod 3)`, then every nonzero vector of `ℓ²` is
hypercyclic for `f(T)` and for `f(T)^*`. -/
theorem hypercyclic_of_cyclic (hα0 : 0 < α) (hα1 : α < 1 / 2) (hι : IsTowerEmbedding 𝔗 ι)
    (hT : IsLimitOp 𝔗 ι T) (hq : ∀ q ∈ QiTargets, {n | n % 3 = 2 ∧ 𝔠.q n = q}.Infinite)
    (hcyc : ∀ x : L2, x ≠ 0 → IsCyclic T x) {x : L2} (hx : x ≠ 0) :
    IsHypercyclic (aeval T (fPoly α)) x ∧
      IsHypercyclic (ContinuousLinearMap.adjoint (aeval T (fPoly α))) x := by
  refine ⟨isHypercyclic_of_aeval_mem (hcyc x hx) (aeval_mem_of_targets isClosed_closure fun q hqm =>
      (𝔠.aeval_mem_closure_orbit hα0 hα1 hι hT (hq q hqm) x).1),
    isHypercyclic_of_aeval_mem (isCyclic_adjoint hcyc hx) (aeval_mem_of_targets isClosed_closure
      fun q hqm => ?_)⟩
  -- `q(T^*) = q̄(T)^*`, and `q̄` is a target
  have := (𝔠.aeval_mem_closure_orbit hα0 hα1 hι hT (hq _ (conjPoly_mem_QiTargets hqm)) x).2
  rwa [← aeval_adjoint_conjPoly T (conjPoly q), conjPoly_conjPoly] at this

/-- **Theorem 3.5(d)** (`thm:towers`), from Theorem 3.5(b), the argument `TowerCyclicity`, which
`towerCyclicity` proves. Let `T` be the limit operator of a tower with (H1)–(H6). If every `q ∈ (ℚ+iℚ)[z]` with
`q(1) ≠ 0` equals `q_n` for infinitely many `n ≡ 2 (mod 3)`, then every nonzero vector of `ℓ²` is hypercyclic
for `f(T)` and for `f(T)^*`. -/
theorem hypercyclic (hTC : TowerCyclicity) (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T)
    (hq : ∀ q ∈ QiTargets, {n | n % 3 = 2 ∧ 𝔠.q n = q}.Infinite) :
    ∀ x : L2, x ≠ 0 → IsHypercyclic (aeval T (fPoly α)) x ∧
      IsHypercyclic (ContinuousLinearMap.adjoint (aeval T (fPoly α))) x :=
  fun _ hx => 𝔠.hypercyclic_of_cyclic hα0 hα1 hι hT hq (hTC 𝔗 ι hι T hT) hx

end ConvData

end InvSubset
