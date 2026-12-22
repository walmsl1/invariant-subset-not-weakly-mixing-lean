import InvSubset.IH.Model.Nodes
import InvSubset.IH.Nilpotent.Replace
import InvSubset.IH.Util.NearIsometry
import InvSubset.Blocks.Hankel

/-!
# The conversion step with a form (paper Theorem 6.8)

Paper labels: `thm:conversion-form` (Theorem 6.8), `subsec:cv-proof` (Section 6.5),
 `eq:cv-eps1` (6.27), `eq:cv-gamma` (6.28), `eq:cv-Ynorm` (6.29), `eq:cv-Nc` (6.30),
 `eq:cv-pert` (6.31), `eq:cv-restr` (6.32), `eq:cv-J` (6.33), `eq:cv-constants` (6.2),
 `eq:cv-gamma0` (6.23), `cor:cv-model` (Corollary 6.5), `prop:cv-nilpotent` (Proposition 6.7),
 `def:convstep` (Definition 3.1).

Paper (`sec_conversion.tex`), Section 6.5:

> **Theorem 6.8.** Let `(K,t,e)` be a block of dimension `d` and `β_K` a bilinear form on `K` which
> is balanced for `t`. Let `q` be a polynomial with `q(1) ≠ 0`, and let `ρ > 1`, `η ∈ (0,1]`,
> `δ, ε > 0`, and let `c_0 ≥ 0` be an integer. Then there are an integer `c ≥ c_0`, a block
> `(E,S,v)`, an isometry `J : K → E`, and a bilinear form `β` on `E` such that:
> (a) `(E,S,v)`, `J`, and `c` form a conversion step for `(K,t,e)` with target `q` and parameters
>     `(ρ,η)`, and `dim E ≥ max{d,c}`;
> (b) `β` is balanced for `S`, and `‖β‖ ≤ (1+δ)‖β_K‖`;
> (c) `|β(Ja,Jb) - β_K(a,b)| ≤ (ε + (η/5)(1+δ)‖β_K‖) ‖a‖ ‖b‖` for all `a, b ∈ K`.

What the proof uses, in the paper's words:

> `M = max{‖t‖,ρ}`, `B_t = max_{0≤j<d} ‖t^j‖`, `C_q = max{‖q(t)‖, ρ^{deg q}|q|₁}`        (6.2)
> `ε_1(2 + 36κ[(M+2)^d + B_t + C_q + 1]) ≤ η`, and `ε_2 = 2κε_1`                          (6.27)
> `c̄ = max{d,c}`, `γ = ε_1/(3c̄(M+2)^{c̄-1})`                                               (6.28)
> `‖Y‖ < ρ`, `‖f(Y)^c‖ ≤ C_q + γ`                                                         (6.29)
> `N ≥ c`                                                                                 (6.30)
> `‖p(Q) - p(S_1)‖ ≤ (ε_1/3)|p|₁` if `deg p ≤ c̄`                                          (6.31)
> `v = Ĵe`, `E = span{Q^jv : j ≥ 0}`, `S = Q|_E`; `p(S) = p(Q)|_E`, `p(S)^* = P_E p(Q)^*|_E` (6.32)
> `J : K → E` is an isometry with `‖J - Ĵ‖ ≤ 5ε_2 = 10κε_1`                               (6.33)

**Lean.** `conversion_form` is Theorem 6.8. The new block and its form are a `Level`; `θ` and `μ̄` pass
through unchanged. What the proof uses of Corollary 6.5 is `model_form` (`IH/Model/Nodes.lean`). The
proof is the paper's, Steps 0 to 5:
* Step 0: `ConvStep.exists_eps1`. Steps 1 and 2 are in the proof of the theorem.
* Step 3: `HoldsL.directSum`, (L1)–(L4) for `(S_0 ⊕ Y, Ĵ, c)`. `ConvStep.inlₗᵢ` is `x ↦ x ⊕ 0`.
* Step (4a): `ConvStep.cyclicSpan Q v` is `E`, and `ConvStep.isBlock_cyclicSpan` says that `(E,S,v)`
  is a block of dimension `N`. `S = Q|_E` is Mathlib's `Q.restrict`.
* (6.32): `ConvStep.coe_aeval_restrict` and `ConvStep.adjoint_aeval_restrict`, for every invariant
  subspace.
* Step (4b): `ConvStep.exists_isometry_into`, from `exists_linearIsometry_near`.
* Step (4c) in two halves: `HoldsL.perturb` passes from `(S_1, Ĵ)` to `(Q, J)` on `H`, and
  `HoldsL.restrict` from `(Q, J)` on `H` to `(S, J)` on `E`.
* Step 5: `ConvStep.restrictForm`, `ConvStep.norm_form_sub_le`.

Differences from the paper: `DEVIATIONS.md`, IH8.1 to IH8.4.
-/

open Polynomial ContinuousLinearMap Module

noncomputable section

namespace InvSubset

namespace ConvStep

/-! ### The restriction of an operator to an invariant subspace -/

section Restrict

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Q : H →L[ℂ] H}
  {E : Submodule ℂ H}

/-- (6.32), first half: `p(S) = p(Q)|_E` for `S = Q|_E`. -/
theorem subtypeL_comp_aeval_restrict (hE : ∀ x ∈ E, Q x ∈ E) (p : ℂ[X]) :
    E.subtypeL ∘L aeval (Q.restrict hE) p = aeval Q p ∘L E.subtypeL :=
  comp_aeval_eq (A := Q.restrict hE) (B := Q) (D := E.subtypeL) rfl p

theorem coe_aeval_restrict (hE : ∀ x ∈ E, Q x ∈ E) (p : ℂ[X]) (x : E) :
    (aeval (Q.restrict hE) p x : H) = aeval Q p (x : H) :=
  congrArg (fun T : E →L[ℂ] H => T x) (subtypeL_comp_aeval_restrict hE p)

theorem coe_restrict_pow (hE : ∀ x ∈ E, Q x ∈ E) (n : ℕ) (x : E) :
    ((Q.restrict hE ^ n) x : H) = (Q ^ n) (x : H) := by
  simpa using coe_aeval_restrict hE (X ^ n) x

variable [CompleteSpace H] [CompleteSpace E]

omit [CompleteSpace H] in
theorem orthogonalProjectionOnto_comp_subtypeL :
    E.orthogonalProjectionOnto ∘L E.subtypeL = 1 := by
  ext1 x
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x

omit [CompleteSpace H] in
theorem aeval_restrict_eq (hE : ∀ x ∈ E, Q x ∈ E) (p : ℂ[X]) :
    aeval (Q.restrict hE) p = E.orthogonalProjectionOnto ∘L aeval Q p ∘L E.subtypeL := by
  rw [← subtypeL_comp_aeval_restrict hE, ← ContinuousLinearMap.comp_assoc,
    orthogonalProjectionOnto_comp_subtypeL]
  rfl

/-- (6.32), second half: `p(S)^* = P_E p(Q)^*|_E` for `S = Q|_E`. -/
theorem adjoint_aeval_restrict (hE : ∀ x ∈ E, Q x ∈ E) (p : ℂ[X]) :
    adjoint (aeval (Q.restrict hE) p) =
      E.orthogonalProjectionOnto ∘L adjoint (aeval Q p) ∘L E.subtypeL := by
  rw [aeval_restrict_eq, adjoint_comp, adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]

omit [CompleteSpace H] in
theorem norm_proj_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : F →L[ℂ] H) :
    ‖E.orthogonalProjectionOnto ∘L A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x =>
    (E.norm_orthogonalProjectionOnto_apply_le _).trans (A.le_opNorm x)

omit [CompleteSpace H] [CompleteSpace E] in
theorem norm_comp_subtypeL_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : H →L[ℂ] F) : ‖A ∘L E.subtypeL‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x => A.le_opNorm (x : H)

/-- (L1)–(L4) pass from `Q` on `H` to `S = Q|_E`, with the same `η`, if the isometry maps into the
invariant subspace `E`. -/
theorem _root_.InvSubset.HoldsL.restrict {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {α : ℝ} {t : K →L[ℂ] K} {d : ℕ} {J : K →ₗᵢ[ℂ] E} {q : ℂ[X]} {c : ℕ} {ρ η : ℝ}
    (hE : ∀ x ∈ E, Q x ∈ E) (h : HoldsL α t d Q (E.subtypeₗᵢ.comp J) q c ρ η) :
    HoldsL α t d (Q.restrict hE) J q c ρ η := by
  have hJ : (E.subtypeₗᵢ.comp J).toContinuousLinearMap = E.subtypeL ∘L J.toContinuousLinearMap :=
    rfl
  have hPJ : J.toContinuousLinearMap = E.orthogonalProjectionOnto ∘L
      (E.subtypeₗᵢ.comp J).toContinuousLinearMap := by
    rw [hJ, ← ContinuousLinearMap.comp_assoc, orthogonalProjectionOnto_comp_subtypeL]; rfl
  have fwd (p : ℂ[X]) (T : K →L[ℂ] K) :
      ‖aeval (Q.restrict hE) p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T‖ ≤
        ‖aeval Q p ∘L (E.subtypeₗᵢ.comp J).toContinuousLinearMap -
          (E.subtypeₗᵢ.comp J).toContinuousLinearMap ∘L T‖ := by
    refine le_of_eq_of_le (congrArg norm ?_) (norm_proj_comp_le (E := E) _)
    rw [comp_sub, ← ContinuousLinearMap.comp_assoc _ _ T, ← hPJ, aeval_restrict_eq hE, hJ]
    rfl
  have adj (p : ℂ[X]) (T : K →L[ℂ] K) :
      ‖adjoint (aeval (Q.restrict hE) p) ∘L J.toContinuousLinearMap -
          J.toContinuousLinearMap ∘L T‖ ≤
        ‖adjoint (aeval Q p) ∘L (E.subtypeₗᵢ.comp J).toContinuousLinearMap -
          (E.subtypeₗᵢ.comp J).toContinuousLinearMap ∘L T‖ := by
    refine le_of_eq_of_le (congrArg norm ?_) (norm_proj_comp_le (E := E) _)
    rw [comp_sub, ← ContinuousLinearMap.comp_assoc _ _ T, ← hPJ, adjoint_aeval_restrict hE, hJ]
    rfl
  have nrm (p : ℂ[X]) : ‖aeval (Q.restrict hE) p‖ ≤ ‖aeval Q p‖ := by
    rw [aeval_restrict_eq hE]
    exact (norm_proj_comp_le _).trans (norm_comp_subtypeL_le _)
  refine ⟨fun p hp => (fwd p _).trans (h.L1_fwd p hp), fun p hp => (adj p _).trans (h.L1_adj p hp),
    fun p hp => (nrm p).trans (h.L2_norm p hp), fun p hp => ?_, (fwd _ _).trans h.L3_fwd,
    (adj _ _).trans h.L3_adj, (nrm _).trans h.L4⟩
  refine le_trans ?_ (h.L2_diff p hp)
  refine le_of_eq_of_le (congrArg norm ?_)
    ((norm_proj_comp_le (E := E) _).trans (norm_comp_subtypeL_le (E := E) _))
  have hadj : adjoint (E.subtypeₗᵢ.comp J).toContinuousLinearMap ∘L E.subtypeL =
      adjoint J.toContinuousLinearMap := by
    rw [hJ, adjoint_comp, Submodule.adjoint_subtypeL, ContinuousLinearMap.comp_assoc,
      orthogonalProjectionOnto_comp_subtypeL]
    rfl
  rw [ContinuousLinearMap.sub_comp, comp_sub, aeval_restrict_eq hE]
  congr 1
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hadj]
  exact congrArg (fun A : K →L[ℂ] E => A ∘L aeval t p ∘L adjoint J.toContinuousLinearMap) hPJ

end Restrict

/-! ### The cyclic subspace -/

section Cyclic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Q : H →L[ℂ] H} {v : H}

/-- The paper's `E = span{Q^jv : j ≥ 0}`. -/
def cyclicSpan (Q : H →L[ℂ] H) (v : H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun j : ℕ => (Q ^ j) v)

theorem pow_mem_cyclicSpan (j : ℕ) : (Q ^ j) v ∈ cyclicSpan Q v :=
  Submodule.subset_span ⟨j, rfl⟩

theorem self_mem_cyclicSpan : v ∈ cyclicSpan Q v := pow_mem_cyclicSpan (Q := Q) (v := v) 0

/-- `E` is invariant under `Q`. -/
theorem map_mem_cyclicSpan (x : H) (hx : x ∈ cyclicSpan Q v) : Q x ∈ cyclicSpan Q v := by
  have h : cyclicSpan Q v ≤ (cyclicSpan Q v).comap (Q : H →ₗ[ℂ] H) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have h1 := pow_mem_cyclicSpan (Q := Q) (v := v) (j + 1)
    rw [pow_succ'] at h1
    exact h1
  exact h hx

/-- If `Q^N = 0` and `Q^{N-1}v ≠ 0`, then `v, Qv, …, Q^{N-1}v` are linearly independent. -/
theorem linearIndependent_pow_apply {N : ℕ} (h0 : Q ^ N = 0) (h1 : (Q ^ (N - 1)) v ≠ 0) :
    LinearIndependent ℂ fun i : Fin N => (Q ^ (i : ℕ)) v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hz (m : ℕ) (hm : N ≤ m) : (Q ^ m) v = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, h0, zero_mul]; rfl
  suffices h : ∀ (n : ℕ) (hn : n < N), g ⟨n, hn⟩ = 0 from fun i => h i i.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h2 := congrArg (Q ^ (N - 1 - n)) hg
    rw [map_sum, map_zero, Finset.sum_eq_single ⟨n, hn⟩] at h2
    · rw [map_smul, ← clm_mul_apply, ← pow_add, show N - 1 - n + n = N - 1 by omega] at h2
      exact (smul_eq_zero.1 h2).resolve_right h1
    · intro j _ hj
      rcases lt_or_gt_of_ne (fun h => hj (Fin.ext h) : (j : ℕ) ≠ n) with h | h
      · rw [ih j h j.2, zero_smul, map_zero]
      · rw [map_smul, ← clm_mul_apply, ← pow_add, hz _ (by omega), smul_zero]
    · simp

/-- Step (4a): if `Q^N = 0` and `Q^{N-1}v ≠ 0`, the cyclic subspace with `S = Q|_E` and `v` is a
block of dimension exactly `N`. -/
theorem isBlock_cyclicSpan {N : ℕ} (h0 : Q ^ N = 0) (h1 : (Q ^ (N - 1)) v ≠ 0) :
    IsBlock (Q.restrict (map_mem_cyclicSpan (Q := Q) (v := v)))
      (⟨v, self_mem_cyclicSpan⟩ : cyclicSpan Q v) N := by
  set S := Q.restrict (map_mem_cyclicSpan (Q := Q) (v := v)) with hS
  set v' : cyclicSpan Q v := ⟨v, self_mem_cyclicSpan⟩ with hv'
  have hN : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    refine h1 ?_
    have h2 : (1 : H →L[ℂ] H) = 0 := by simpa using h0
    calc (Q ^ (0 - 1)) v = (1 : H →L[ℂ] H) v := by simp
      _ = 0 := by rw [h2]; rfl
  have hc (n : ℕ) (x : cyclicSpan Q v) : ((S ^ n) x : H) = (Q ^ n) (x : H) := coe_restrict_pow _ n x
  have hS0 : S ^ N = 0 := by
    ext x
    rw [hc, h0]; rfl
  have hS1 : (S ^ (N - 1)) v' ≠ 0 := fun h => h1 (by rw [← hc (N - 1) v', h]; rfl)
  have hspan : Submodule.span ℂ (Set.range fun i : Fin N => (S ^ (i : ℕ)) v') = ⊤ := by
    apply Submodule.map_injective_of_injective (cyclicSpan Q v).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact ((S ^ (i : ℕ)) v').2
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j < N
      · exact Submodule.subset_span ⟨⟨j, hj⟩, hc j v'⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        have : (Q ^ (N + k)) v = 0 := by rw [pow_add, h0, zero_mul]; rfl
        simp only [this]
        exact Submodule.zero_mem _
  refine ⟨hN, ?_, hS0, hspan⟩
  rw [finrank_eq_card_basis (Basis.mk (linearIndependent_pow_apply hS0 hS1) hspan.ge),
    Fintype.card_fin]

end Cyclic

/-! ### Step 3: the operator `S_1 = S_0 ⊕ Y` -/

/-- `‖p(Y)‖ ≤ r^d |p|₁` if `‖Y‖ ≤ r`, `r ≥ 1` and `deg p ≤ d`. -/
theorem norm_aeval_le_pow_mul_l1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Y : H →L[ℂ] H} {r : ℝ} (hr : 1 ≤ r) (hY : ‖Y‖ ≤ r) {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d) :
    ‖aeval Y p‖ ≤ r ^ d * l1 p := by
  refine Gadget.norm_aeval_le_mul_l1 Y (d := d + 1) (fun k hk => ?_) (Nat.lt_succ_of_le hp)
  have h1 : r ^ k ≤ r ^ d := pow_le_pow_right₀ hr (Nat.lt_succ_iff.1 hk)
  cases k with
  | zero => rw [pow_zero] at h1 ⊢; exact norm_id_le.trans h1
  | succ k =>
    exact (norm_pow_le' Y k.succ_pos).trans ((pow_le_pow_left₀ (norm_nonneg _) hY _).trans h1)

section Sum

variable {K E₀ G : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The isometry `x ↦ x ⊕ 0` of `E_0` into `E_0 ⊕ G°`. -/
def inlₗᵢ (E₀ G : Type*) [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] : E₀ →ₗᵢ[ℂ] WithLp 2 (E₀ × G) where
  toFun x := WithLp.toLp 2 (x, 0)
  map_add' x y := by rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  norm_map' x := by simp

omit [CompleteSpace E₀] [CompleteSpace G] in
theorem inlₗᵢ_apply (x : E₀) : inlₗᵢ E₀ G x = WithLp.toLp 2 (x, 0) := rfl

/-- The adjoint of `a ↦ Ĵa ⊕ 0` is `x ⊕ x° ↦ Ĵ^*x`. -/
theorem adjoint_inl_comp_apply (J : K →ₗᵢ[ℂ] E₀) (z : WithLp 2 (E₀ × G)) :
    adjoint ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap z =
      adjoint J.toContinuousLinearMap z.fst := by
  refine ext_inner_right ℂ fun a => ?_
  rw [adjoint_inner_left, adjoint_inner_left, WithLp.prod_inner_apply]
  change inner ℂ z.fst (J a) + inner ℂ z.snd (0 : G) = _
  rw [inner_zero_right, add_zero]
  rfl

/-- **Step 3**: if (L1)–(L4) hold for `(S_0, Ĵ, c)`, `‖Y‖ ≤ ρ` and `‖f(Y)^c‖ ≤ C_q + η`, then
(L1)–(L4) hold for `(S_0 ⊕ Y, Ĵ, c)`, with the same `η`. -/
theorem _root_.InvSubset.HoldsL.directSum {α : ℝ} {t : K →L[ℂ] K} {d : ℕ}
    {S₀ : E₀ →L[ℂ] E₀} {J : K →ₗᵢ[ℂ] E₀}
    {q : ℂ[X]} {c : ℕ} {ρ η : ℝ} (h : HoldsL α t d S₀ J q c ρ η) (hρ : 1 ≤ ρ) (hη : 0 ≤ η)
    {Y : G →L[ℂ] G} (hY : ‖Y‖ ≤ ρ)
    (hYc : ‖aeval Y (fPoly α ^ c)‖ ≤ max ‖aeval t q‖ (ρ ^ q.natDegree * l1 q) + η) :
    HoldsL α t d (sumOp S₀ Y) ((inlₗᵢ E₀ G).comp J) q c ρ η := by
  have hcomp {A : E₀ →L[ℂ] E₀} (B : G →L[ℂ] G) (T : K →L[ℂ] K) :
      ‖sumOp A B ∘L ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap -
          ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap ∘L T‖ ≤
        ‖A ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T‖ := by
    refine opNorm_le_bound _ (norm_nonneg _) fun a => ?_
    have h1 : (sumOp A B ∘L ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap -
        ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap ∘L T) a =
        inlₗᵢ E₀ G ((A ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) a) := by
      change WithLp.toLp 2 (A (J a), B 0) - inlₗᵢ E₀ G (J (T a)) = inlₗᵢ E₀ G (A (J a) - J (T a))
      rw [map_zero, map_sub]; rfl
    rw [h1, LinearIsometry.norm_map]
    exact le_opNorm _ _
  have hYp (p : ℂ[X]) (hp : p.natDegree ≤ d) : ‖aeval Y p‖ ≤ ρ ^ d * l1 p :=
    norm_aeval_le_pow_mul_l1 hρ hY hp
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · rw [aeval_sumOp]; exact (hcomp _ _).trans (h.L1_fwd p hp)
  · rw [aeval_sumOp, adjoint_sumOp]; exact (hcomp _ _).trans (h.L1_adj p hp)
  · rw [aeval_sumOp]
    have hl := mul_nonneg hη (Grid.l1_nonneg p)
    exact norm_sumOp_le (h.L2_norm p hp)
      ((hYp p hp).trans ((le_max_right _ _).trans (le_add_of_nonneg_right hl)))
  · have h1 : aeval (sumOp S₀ Y) p - ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap ∘L
        aeval t p ∘L adjoint ((inlₗᵢ E₀ G).comp J).toContinuousLinearMap =
        sumOp (aeval S₀ p - J.toContinuousLinearMap ∘L aeval t p ∘L
          adjoint J.toContinuousLinearMap) (aeval Y p) := by
      ext1 z
      rw [aeval_sumOp]
      simp only [sub_apply, comp_apply, adjoint_inl_comp_apply]
      refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
      change aeval Y p z.snd - 0 = aeval Y p z.snd
      rw [sub_zero]
    rw [h1]
    refine norm_sumOp_le (h.L2_diff p hp) ((hYp p hp).trans ?_)
    have hl := mul_nonneg hη (Grid.l1_nonneg p)
    rw [add_mul]; linarith
  · rw [aeval_sumOp]; exact (hcomp _ _).trans h.L3_fwd
  · rw [aeval_sumOp, adjoint_sumOp]; exact (hcomp _ _).trans h.L3_adj
  · rw [aeval_sumOp]; exact norm_sumOp_le h.L4 hYc

end Sum

/-! ### Step (4c): the change from `(S_1, Ĵ)` to `(Q, J)` -/

section Perturb

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_adjoint_le {A : H →L[ℂ] H} {a : ℝ} (hA : ‖A‖ ≤ a) : ‖adjoint A‖ ≤ a := by
  rw [LinearIsometryEquiv.norm_map]; exact hA

omit [CompleteSpace K] [CompleteSpace H] in
/-- One estimate for (L1) and (L3):
`‖A'J - JT‖ ≤ ‖A' - A‖ + ‖A‖ ‖J - Ĵ‖ + ‖AĴ - ĴT‖ + ‖Ĵ - J‖ ‖T‖`. -/
theorem norm_comp_sub_comp_le {A A' : H →L[ℂ] H} {T : K →L[ℂ] K} (J J₀ : K →ₗᵢ[ℂ] H)
    {a b m r s : ℝ} (hA : ‖A' - A‖ ≤ a) (hm : ‖A‖ ≤ m)
    (hr : ‖J.toContinuousLinearMap - J₀.toContinuousLinearMap‖ ≤ r)
    (hb : ‖A ∘L J₀.toContinuousLinearMap - J₀.toContinuousLinearMap ∘L T‖ ≤ b) (hs : ‖T‖ ≤ s) :
    ‖A' ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T‖ ≤ a + m * r + b + r * s := by
  set j := J.toContinuousLinearMap
  set j₀ := J₀.toContinuousLinearMap
  have h1 : A' ∘L j - j ∘L T =
      (A' - A) ∘L j + A ∘L (j - j₀) + (A ∘L j₀ - j₀ ∘L T) + (j₀ - j) ∘L T := by
    ext x; simp only [sub_apply, add_apply, comp_apply, map_sub]; abel
  have hj : ‖j‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  have ha0 := (norm_nonneg _).trans hA
  have hm0 := (norm_nonneg _).trans hm
  have hr0 := (norm_nonneg _).trans hr
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hb)) ?_)
  · calc _ ≤ ‖A' - A‖ * ‖j‖ := opNorm_comp_le _ _
      _ ≤ a * 1 := mul_le_mul hA hj (norm_nonneg _) ha0
      _ = a := mul_one a
  · exact (opNorm_comp_le _ _).trans (mul_le_mul hm hr (norm_nonneg _) hm0)
  · rw [norm_sub_rev] at hr
    exact (opNorm_comp_le _ _).trans (mul_le_mul hr hs (norm_nonneg _) hr0)

/-- The second estimate of (L2):
`‖A' - JTJ^*‖ ≤ ‖A' - A‖ + ‖A - ĴTĴ^*‖ + 2‖J - Ĵ‖ ‖T‖`. -/
theorem norm_sub_comp_adjoint_le {A A' : H →L[ℂ] H} {T : K →L[ℂ] K} (J J₀ : K →ₗᵢ[ℂ] H)
    {a b r s : ℝ} (hA : ‖A' - A‖ ≤ a)
    (hr : ‖J.toContinuousLinearMap - J₀.toContinuousLinearMap‖ ≤ r)
    (hb : ‖A - J₀.toContinuousLinearMap ∘L T ∘L adjoint J₀.toContinuousLinearMap‖ ≤ b)
    (hs : ‖T‖ ≤ s) :
    ‖A' - J.toContinuousLinearMap ∘L T ∘L adjoint J.toContinuousLinearMap‖ ≤
      a + b + 2 * (r * s) := by
  set j := J.toContinuousLinearMap
  set j₀ := J₀.toContinuousLinearMap
  have hr0 := (norm_nonneg _).trans hr
  have hs0 := (norm_nonneg _).trans hs
  have h3 : A' - j ∘L T ∘L adjoint j = (A' - A) + (A - j₀ ∘L T ∘L adjoint j₀) +
      ((j₀ - j) ∘L T ∘L adjoint j₀ + j ∘L T ∘L (adjoint j₀ - adjoint j)) := by
    ext x; simp only [sub_apply, add_apply, comp_apply, map_sub]; abel
  have hjn : ‖j‖ ≤ 1 := J.norm_toContinuousLinearMap_le
  have hjn₀ : ‖adjoint j₀‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact J₀.norm_toContinuousLinearMap_le
  have hd1 : ‖j₀ - j‖ ≤ r := by rwa [norm_sub_rev]
  have hd2 : ‖adjoint j₀ - adjoint j‖ ≤ r := by
    rwa [← map_sub, LinearIsometryEquiv.norm_map]
  have h4 : ‖(j₀ - j) ∘L T ∘L adjoint j₀‖ ≤ r * (s * 1) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hd1 ((opNorm_comp_le _ _).trans
      (mul_le_mul hs hjn₀ (norm_nonneg _) hs0)) (norm_nonneg _) hr0)
  have h5 : ‖j ∘L T ∘L (adjoint j₀ - adjoint j)‖ ≤ 1 * (s * r) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hjn ((opNorm_comp_le _ _).trans
      (mul_le_mul hs hd2 (norm_nonneg _) hs0)) (norm_nonneg _) zero_le_one)
  rw [h3]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hb))
    ((norm_add_le _ _).trans (add_le_add h4 h5)))).trans_eq (by ring)

/-- **Step (4c)**: (L1)–(L4) for `(S_1, Ĵ, c)` with `ε_1` give (L1)–(L4) for `(Q, J, c)` with `η`,
if `p(Q)` is close to `p(S_1)`, `‖J - Ĵ‖ ≤ r`, and the errors add up to at most `η`. -/
theorem _root_.InvSubset.HoldsL.perturb {α : ℝ} {t : K →L[ℂ] K} {d : ℕ}
    {S₁ Q : H →L[ℂ] H} {J₀ J : K →ₗᵢ[ℂ] H}
    {q : ℂ[X]} {c : ℕ} {ρ ε₁ η r M B : ℝ} (h : HoldsL α t d S₁ J₀ q c ρ ε₁) (hε₁ : 0 ≤ ε₁)
    (hM : 1 ≤ M) (hS₁ : ‖S₁‖ ≤ M) (hB : ∀ p : ℂ[X], ‖aeval t p‖ ≤ B * l1 p)
    (hQ : ∀ p : ℂ[X], p.natDegree ≤ d → ‖aeval Q p - aeval S₁ p‖ ≤ ε₁ / 3 * l1 p)
    (hQc : ‖aeval Q (fPoly α ^ c) - aeval S₁ (fPoly α ^ c)‖ ≤ ε₁ / 3)
    (hr : ‖J.toContinuousLinearMap - J₀.toContinuousLinearMap‖ ≤ r)
    (h1 : 2 * ε₁ + r * (M ^ d + 2 * B) ≤ η)
    (h2 : 2 * ε₁ + r * (2 * max ‖aeval t q‖ (ρ ^ q.natDegree * l1 q) + ε₁) ≤ η) :
    HoldsL α t d Q J q c ρ η := by
  set Cq := max ‖aeval t q‖ (ρ ^ q.natDegree * l1 q) with hCq
  have hr0 := (norm_nonneg _).trans hr
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB (C 1))
    rwa [show l1 (C (1 : ℂ)) = 1 by simpa using Gadget.l1_C_mul_X_pow 1 0, mul_one] at this
  have hMd : 0 ≤ M ^ d := by positivity
  have h2η : 2 * ε₁ ≤ η := by linarith [mul_nonneg hr0 (by positivity : 0 ≤ M ^ d + 2 * B)]
  have hSp (p : ℂ[X]) (hp : p.natDegree ≤ d) : ‖aeval S₁ p‖ ≤ M ^ d * l1 p :=
    norm_aeval_le_pow_mul_l1 hM hS₁ hp
  have hL1 (p : ℂ[X]) : ε₁ / 3 * l1 p + M ^ d * l1 p * r + ε₁ * l1 p + r * (B * l1 p) ≤
      η * l1 p := by
    have hl := Grid.l1_nonneg p
    have h3 : (ε₁ / 3 + M ^ d * r + ε₁ + r * B) * l1 p ≤ η * l1 p := by
      refine mul_le_mul_of_nonneg_right ?_ hl
      linarith [mul_nonneg hr0 hB0]
    linarith
  have hL2 (p : ℂ[X]) : ε₁ / 3 * l1 p + (ρ ^ d + ε₁) * l1 p + 2 * (r * (B * l1 p)) ≤
      (ρ ^ d + η) * l1 p := by
    have hl := Grid.l1_nonneg p
    have h3 : (ε₁ / 3 + (ρ ^ d + ε₁) + 2 * (r * B)) * l1 p ≤ (ρ ^ d + η) * l1 p := by
      refine mul_le_mul_of_nonneg_right ?_ hl
      linarith [mul_nonneg hr0 hMd]
    linarith
  have hL3 : ε₁ / 3 + (Cq + ε₁) * r + ε₁ + r * Cq ≤ η := by linarith
  have hadj {A A' : H →L[ℂ] H} {a : ℝ} (hA : ‖A' - A‖ ≤ a) : ‖adjoint A' - adjoint A‖ ≤ a := by
    rw [← map_sub]; exact norm_adjoint_le hA
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · exact (norm_comp_sub_comp_le J J₀ (hQ p hp) (hSp p hp) hr (h.L1_fwd p hp) (hB p)).trans (hL1 p)
  · have h3 := hadj (hQ p hp)
    have h4 := norm_adjoint_le (hSp p hp)
    have h5 := norm_adjoint_le (hB p)
    exact (norm_comp_sub_comp_le J J₀ h3 h4 hr (h.L1_adj p hp) h5).trans (hL1 p)
  · have hl := Grid.l1_nonneg p
    have h3 := norm_le_norm_add_norm_sub' (aeval Q p) (aeval S₁ p)
    have h4 := h.L2_norm p hp
    have h5 := hQ p hp
    have h6 := mul_le_mul_of_nonneg_right h2η hl
    linarith [mul_nonneg hε₁ hl]
  · refine (norm_sub_comp_adjoint_le J J₀ (hQ p hp) hr (h.L2_diff p hp) (hB p)).trans ?_
    linarith [hL2 p]
  · exact (norm_comp_sub_comp_le J J₀ hQc h.L4 hr h.L3_fwd (le_max_left _ _)).trans hL3
  · have h3 := hadj hQc
    have h4 := norm_adjoint_le h.L4
    have h5 := norm_adjoint_le (le_max_left ‖aeval t q‖ (ρ ^ q.natDegree * l1 q))
    exact (norm_comp_sub_comp_le J J₀ h3 h4 hr h.L3_adj h5).trans hL3
  · have h3 := norm_le_norm_add_norm_sub' (aeval Q (fPoly α ^ c)) (aeval S₁ (fPoly α ^ c))
    linarith [h.L4]

end Perturb

/-! ### Step (4b): the isometry -/

section Isometry

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {E : Submodule ℂ H}
  [CompleteSpace E]

/-- **Step (4b)**, (6.33): if `w_j ∈ E` and `‖w_j - Ĵt^je‖ ≤ 2ε_1` for `j < d`, and
`ε_2 = 2κε_1 ≤ 1/18`, there is an isometry `J : K → E` with `‖J - Ĵ‖ ≤ 5ε_2`. (In the paper
`w_j = Q^jv`.) -/
theorem exists_isometry_into {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (J₀ : K →ₗᵢ[ℂ] H)
    {w : Fin d → E} {ε₁ ε₂ : ℝ} (hw : ∀ i, ‖(w i : H) - J₀ ((t ^ (i : ℕ)) e)‖ ≤ 2 * ε₁)
    (hε₂ : ε₂ = 2 * hb.kappa * ε₁) (h18 : ε₂ ≤ 1 / 18) :
    ∃ J : K →ₗᵢ[ℂ] E,
      ‖(E.subtypeₗᵢ.comp J).toContinuousLinearMap - J₀.toContinuousLinearMap‖ ≤ 5 * ε₂ := by
  -- `A t^je = w_j`
  set A : K →L[ℂ] E := LinearMap.toContinuousLinearMap (hb.powBasis.constr ℂ w) with hA
  have hAw (i : Fin d) : A ((t ^ (i : ℕ)) e) = w i := by
    rw [← hb.powBasis_apply]
    exact hb.powBasis.constr_basis ℂ w i
  set A' : K →L[ℂ] H := E.subtypeL ∘L A with hA'
  set j₀ := J₀.toContinuousLinearMap with hj₀
  have h1 : ‖A' - j₀‖ ≤ ε₂ := by
    refine (hb.opNorm_le_kappa_mul (A' - j₀) (C := 2 * ε₁) fun i => ?_).trans_eq
      (by rw [hε₂]; ring)
    have h2 : (A' - j₀) ((t ^ (i : ℕ)) e) = (w i : H) - J₀ ((t ^ (i : ℕ)) e) := by
      rw [← hAw i]; rfl
    rw [h2]; exact hw i
  have h0 : 0 ≤ ε₂ := (norm_nonneg _).trans h1
  have hj₀n : ‖j₀‖ ≤ 1 := J₀.norm_toContinuousLinearMap_le
  have hA'n : ‖A'‖ ≤ 1 + ε₂ := by
    have := norm_le_norm_add_norm_sub' A' j₀
    linarith
  have hAn : ‖A‖ ≤ 1 + ε₂ :=
    (opNorm_le_bound _ (norm_nonneg _) fun x => A'.le_opNorm x).trans hA'n
  -- `‖A^*A - I‖ ≤ 2ε_2 + ε_2² ≤ 3ε_2`
  have h3 : ‖adjoint A ∘L A - 1‖ ≤ 3 * ε₂ := by
    have h4 : adjoint A ∘L A = adjoint A' ∘L A' := by
      rw [hA', adjoint_comp, Submodule.adjoint_subtypeL, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc _ E.subtypeL A, orthogonalProjectionOnto_comp_subtypeL]
      rfl
    have h5 : adjoint j₀ ∘L j₀ = 1 := (norm_map_iff_adjoint_comp_self j₀).1 J₀.norm_map
    have h6 : adjoint A ∘L A - 1 = adjoint (A' - j₀) ∘L A' + adjoint j₀ ∘L (A' - j₀) := by
      rw [h4, ← h5, map_sub, ContinuousLinearMap.sub_comp, comp_sub]; abel
    have h7 : ‖adjoint (A' - j₀)‖ ≤ ε₂ := by rw [LinearIsometryEquiv.norm_map]; exact h1
    have h8 : ‖adjoint j₀‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hj₀n
    rw [h6]
    calc _ ≤ ε₂ * (1 + ε₂) + 1 * ε₂ := (norm_add_le _ _).trans (add_le_add
          ((opNorm_comp_le _ _).trans (mul_le_mul h7 hA'n (norm_nonneg _) h0))
          ((opNorm_comp_le _ _).trans (mul_le_mul h8 h1 (norm_nonneg _) zero_le_one)))
      _ ≤ 3 * ε₂ := by nlinarith
  obtain ⟨J, hJ⟩ := exists_linearIsometry_near A (by linarith) h3
  refine ⟨J, ?_⟩
  have h9 : (E.subtypeₗᵢ.comp J).toContinuousLinearMap - j₀ =
      E.subtypeL ∘L (J.toContinuousLinearMap - A) + (A' - j₀) := by
    ext x; simp [hA', LinearIsometry.coe_toContinuousLinearMap]
  have h10 : ‖E.subtypeL ∘L (J.toContinuousLinearMap - A)‖ ≤ ‖J.toContinuousLinearMap - A‖ :=
    opNorm_le_bound _ (norm_nonneg _) fun x => (J.toContinuousLinearMap - A).le_opNorm x
  rw [h9]
  calc _ ≤ (1 + ε₂) * (3 * ε₂) + ε₂ := (norm_add_le _ _).trans (add_le_add
        (h10.trans (hJ.trans (mul_le_mul_of_nonneg_right hAn (by linarith)))) h1)
    _ ≤ 5 * ε₂ := by nlinarith

end Isometry

/-! ### Step 5: the form -/

section Form

/-- The restriction of a bilinear form to `E × E`. -/
def restrictForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (E : Submodule ℂ H) : E →ₗ[ℂ] E →ₗ[ℂ] ℂ :=
  β.compl₁₂ E.subtype E.subtype

theorem restrictForm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (E : Submodule ℂ H) (x y : E) :
    restrictForm β E x y = β (x : H) (y : H) := rfl

theorem formNorm_restrictForm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (β : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (E : Submodule ℂ H) :
    formNorm (restrictForm β E) ≤ formNorm β :=
  formNorm_le_of_bound _ (formNorm_nonneg _) fun x y => norm_apply_le_formNorm β (x : H) (y : H)

/-- `|β(Ja,Jb) - β(Ĵa,Ĵb)| ≤ 2‖J - Ĵ‖ ‖β‖ ‖a‖ ‖b‖`. -/
theorem norm_form_sub_le {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (β : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (J J₀ : K →ₗᵢ[ℂ] H) {r : ℝ}
    (hr : ‖J.toContinuousLinearMap - J₀.toContinuousLinearMap‖ ≤ r) (a b : K) :
    ‖β (J a) (J b) - β (J₀ a) (J₀ b)‖ ≤ 2 * r * formNorm β * ‖a‖ * ‖b‖ := by
  have h0 := formNorm_nonneg β
  have hd (x : K) : ‖J x - J₀ x‖ ≤ r * ‖x‖ :=
    (J.toContinuousLinearMap - J₀.toContinuousLinearMap).le_of_opNorm_le hr x
  have h1 : β (J a) (J b) - β (J₀ a) (J₀ b) =
      β (J a - J₀ a) (J b) + β (J₀ a) (J b - J₀ b) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]; ring
  have h2 := norm_apply_le_formNorm β (J a - J₀ a) (J b)
  have h3 := norm_apply_le_formNorm β (J₀ a) (J b - J₀ b)
  rw [LinearIsometry.norm_map] at h2 h3
  have h4 : formNorm β * ‖J a - J₀ a‖ * ‖b‖ ≤ formNorm β * (r * ‖a‖) * ‖b‖ := by
    gcongr; exact hd a
  have h5 : formNorm β * ‖a‖ * ‖J b - J₀ b‖ ≤ formNorm β * ‖a‖ * (r * ‖b‖) := by
    gcongr; exact hd b
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  linarith

end Form

/-! ### The constants, and Theorem 6.8 -/

/-- (6.2): the paper's `B_t = max_{j<d} ‖t^j‖`. -/
def blockBound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ) :
    ℝ := ⨆ j : Fin d, ‖t ^ (j : ℕ)‖

theorem blockBound_nonneg {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (t : K →L[ℂ] K) (d : ℕ) : 0 ≤ blockBound t d := Real.iSup_nonneg fun _ => norm_nonneg _

/-- `‖p(t)‖ ≤ B_t |p|₁` for every polynomial `p`, because `t^d = 0`. -/
theorem norm_aeval_le_blockBound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (p : ℂ[X]) :
    ‖aeval t p‖ ≤ blockBound t d * l1 p := by
  refine Gadget.norm_aeval_le_mul_l1 t (d := p.natDegree + 1) (fun k _ => ?_) (Nat.lt_succ_self _)
  by_cases hk : k < d
  · exact le_ciSup (f := fun j : Fin d => ‖t ^ (j : ℕ)‖) (Set.finite_range _).bddAbove ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [pow_add, hb.2.2.1, zero_mul, norm_zero]
    exact blockBound_nonneg t d

/-- (6.27): the tolerance `ε_1`. -/
theorem exists_eps1 {κ b η : ℝ} (hκ : 0 ≤ κ) (hb : 5 ≤ b) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧ ε₁ * (2 + 36 * κ * b) ≤ η ∧ 36 * κ * ε₁ ≤ η / 5 := by
  have h1 : 0 < 2 + 36 * κ * b := by positivity
  have h2 : η / (2 + 36 * κ * b) * (2 + 36 * κ * b) = η := div_mul_cancel₀ _ h1.ne'
  have h3 : 0 < η / (2 + 36 * κ * b) := div_pos hη0 h1
  refine ⟨η / (2 + 36 * κ * b), h3, ?_, h2.le, ?_⟩
  · have : 0 ≤ η / (2 + 36 * κ * b) * (36 * κ * b) := by positivity
    nlinarith
  · set x := η / (2 + 36 * κ * b)
    have : x * (36 * κ) * 5 ≤ x * (36 * κ) * b := by gcongr
    nlinarith

end ConvStep

open ConvStep

/-- **Theorem 6.8** (`thm:conversion-form`), the conversion step with a form. -/
theorem conversion_form {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβK : IsBalanced βK t) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (q : ℂ[X]) (hq : q.eval 1 ≠ 0) {ρ η δ ε : ℝ} (hρ : 1 < ρ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < δ) (hε : 0 < ε) (c₀ : ℕ) {θ μb : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hμb : 0 < μb) :
    ∃ B : Level, B.θ = θ ∧ B.μb = μb ∧ ∃ (J : K →ₗᵢ[ℂ] B.K) (c : ℕ),
      ‖B.e‖ = 1 ∧ c₀ ≤ c ∧ 1 ≤ c ∧ c ≤ B.d ∧ d ≤ B.d ∧
      HoldsL α t d B.T J q c ρ η ∧
      formNorm B.β ≤ (1 + δ) * formNorm βK ∧
      ∀ a b : K, ‖B.β (J a) (J b) - βK a b‖ ≤
        (ε + η / 5 * (1 + δ) * formNorm βK) * ‖a‖ * ‖b‖ := by
  -- the constants (6.2)
  set M := max ‖t‖ ρ with hMdef
  set B := blockBound t d with hBdef
  set Cq := max ‖aeval t q‖ (ρ ^ q.natDegree * l1 q) with hCq
  set κ := hb.kappa with hκ
  have hM : 1 ≤ M := hρ.le.trans (le_max_right _ _)
  have hκ0 : 0 ≤ κ := hb.kappa_nonneg
  have hB0 : 0 ≤ B := blockBound_nonneg t d
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (le_max_left _ _)
  have hB1 : 1 ≤ B := by
    have h1 := (aeval t (1 : ℂ[X])).le_opNorm e
    have h2 := norm_aeval_le_blockBound hb (1 : ℂ[X])
    rw [map_one, show l1 (1 : ℂ[X]) = 1 by simpa using Gadget.l1_C_mul_X_pow 1 0] at h2
    rw [map_one, clm_one_apply, he, mul_one] at h1
    linarith
  have hMd : M ^ d ≤ (M + 2) ^ d := by gcongr; linarith
  have hM3 : 3 ≤ (M + 2) ^ d := by
    calc (3 : ℝ) ≤ (M + 2) ^ 1 := by rw [pow_one]; linarith
      _ ≤ (M + 2) ^ d := pow_le_pow_right₀ (by linarith) hb.1
  -- Step 0: the tolerance
  obtain ⟨ε₁, hε₁, hε₁1, hε₁η, hε₂η⟩ :=
    exists_eps1 (b := (M + 2) ^ d + B + Cq + 1) hκ0 (by linarith) hη0 hη1
  -- Step 1: the model
  obtain ⟨E₀, _, _, _, S₀, J₀, β₀, c, L, ζ, v, hc₀, hc, hζ, hζ1, hζq, hL, hv1, hv, hS₀, -, hL0, hβ₀,
    hβ₀n, hβ₀K⟩ := model_form hb he hβK hα0 hα1 q hq hρ hε₁ hδ hε c₀
  -- Step 2: the nilpotent operator, with `γ` as in (6.28) and `N ≥ c` as in (6.30)
  set m := max d c with hm
  have hm1 : 1 ≤ m := hc.trans (le_max_right _ _)
  set P := (m : ℝ) * (M + 2) ^ (m - 1) with hP
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by linarith))
  set γ := ε₁ / (3 * P) with hγdef
  have hγ : 0 < γ := by positivity
  have hγP : P * γ = ε₁ / 3 := by rw [hγdef]; field_simp
  have hγ1 : γ ≤ ε₁ / 3 := by nlinarith
  obtain ⟨X, hX⟩ := exists_eigenEquiv hL hζ (fun k h0 => by simpa [h0] using hv1 k) hv
  obtain ⟨N, hNc, hN2, hNγ⟩ := exists_nat_le_gammaZero hγ hc X c
  obtain ⟨G, _, _, _, Y, βG, Q, -, hQ, hY, hYc, hβQ, hβQn, hQN, hQN1⟩ :=
    exists_nilpotent_replacement hα0 hα1 hζ (fun k => (hζ1 k).trans_le (min_le_right _ _)) hv1 hv
      hβ₀ hc hγ X hX hN2 hNγ
  -- (6.29)
  have hYρ : ‖Y‖ ≤ ρ := by
    have h1 : (⨆ k, ‖ζ k - 1‖) ≤ (ρ - 1) / 2 :=
      Real.iSup_le (fun k => (hζ1 k).le.trans (min_le_left _ _)) (by linarith)
    linarith
  have hYq : ‖aeval Y (fPoly α ^ c)‖ ≤ Cq + ε₁ := by
    have h1 : (⨆ k, ‖(fPoly α).eval (ζ k)‖ ^ c) ≤ Cq := by
      refine Real.iSup_le (fun k => ?_) hCq0
      have h2 : ‖ζ k‖ ≤ ρ := by
        have h3 := norm_add_le (ζ k - 1) 1
        rw [sub_add_cancel, norm_one] at h3
        linarith [(hζ1 k).le.trans (min_le_left _ _)]
      rw [← norm_pow, hζq k]
      refine le_trans ?_ (le_max_right _ _)
      rw [eval_eq_sum, sum_def, l1, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow, mul_comm]
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) h2 j).trans
        (pow_le_pow_right₀ hρ.le (le_natDegree_of_mem_supp j hj))
    linarith
  -- Step 3: (L1)–(L4) for `S_1 = S_0 ⊕ Y`
  set S₁ := sumOp S₀ Y with hS₁
  set J₁ : K →ₗᵢ[ℂ] WithLp 2 (E₀ × G) := (inlₗᵢ E₀ G).comp J₀ with hJ₁
  have hL1 : HoldsL α t d S₁ J₁ q c ρ ε₁ := hL0.directSum hρ.le hε₁.le hYρ hYq
  have hS₁n : ‖S₁‖ ≤ M := norm_sumOp_le hS₀ (hYρ.trans (le_max_right _ _))
  -- Step 4, (6.31)
  have hQn : ‖Q‖ ≤ M + 2 := by
    have h1 := norm_le_norm_add_norm_sub' Q S₁
    linarith
  have hpert (p : ℂ[X]) (hp : p.natDegree ≤ m) :
      ‖aeval Q p - aeval S₁ p‖ ≤ ε₁ / 3 * l1 p := by
    refine (norm_aeval_sub_aeval_le (r := M + 2) (by linarith) hQn (by linarith) hp).trans ?_
    rw [mul_comm, ← hP, ← hγP]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by linarith))
      (Grid.l1_nonneg p)
  have hpertc : ‖aeval Q (fPoly α ^ c) - aeval S₁ (fPoly α ^ c)‖ ≤ ε₁ / 3 := by
    have h1 := hpert (fPoly α ^ c)
      ((natDegree_fPoly_pow hα0.ne' c).le.trans (le_max_right _ _))
    rwa [l1_fPoly_pow hα0.le (by linarith), mul_one] at h1
  -- Step (4a): the cyclic subspace
  set w := J₁ e with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, LinearIsometry.norm_map, he]
  have hQw : (Q ^ (N - 1)) w ≠ 0 := hQN1 (J₀ e) fun h0 => by
    have h1 := J₀.norm_map e
    rw [h0, he, norm_zero] at h1
    exact zero_ne_one h1
  set E := cyclicSpan Q w with hE
  have hinv : ∀ x ∈ E, Q x ∈ E := map_mem_cyclicSpan
  have hbE : IsBlock (Q.restrict hinv) (⟨w, self_mem_cyclicSpan⟩ : E) N :=
    isBlock_cyclicSpan hQN hQw
  -- Step (4b): the isometry
  obtain ⟨J, hJ⟩ := exists_isometry_into (E := E) hb J₁ (ε₁ := ε₁)
    (w := fun i => ⟨(Q ^ (i : ℕ)) w, pow_mem_cyclicSpan _⟩) (fun i => by
      have hX1 : l1 ((Polynomial.X : ℂ[X]) ^ (i : ℕ)) = 1 := by
        simpa using Gadget.l1_C_mul_X_pow 1 (i : ℕ)
      have hXd : ((Polynomial.X : ℂ[X]) ^ (i : ℕ)).natDegree ≤ d := by
        rw [natDegree_X_pow]; exact i.2.le
      have h1 := hpert (Polynomial.X ^ (i : ℕ)) (hXd.trans (le_max_left _ _))
      have h2 := hL1.L1_fwd (Polynomial.X ^ (i : ℕ)) hXd
      rw [hX1, mul_one, map_pow, map_pow, aeval_X, aeval_X] at h1 h2
      have h3 := le_of_opNorm_le _ h1 w
      have h4 := le_of_opNorm_le _ h2 e
      rw [hw1, mul_one] at h3
      rw [he, mul_one] at h4
      change ‖(Q ^ (i : ℕ)) w - J₁ ((t ^ (i : ℕ)) e)‖ ≤ 2 * ε₁
      have h5 : (Q ^ (i : ℕ)) w - J₁ ((t ^ (i : ℕ)) e) =
        (Q ^ (i : ℕ) - S₁ ^ (i : ℕ)) w + ((S₁ ^ (i : ℕ)) w - J₁ ((t ^ (i : ℕ)) e)) := by
        rw [sub_apply]; abel
      rw [h5]
      refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
      linarith) rfl (by linarith)
  -- Step (4c): (L1)–(L4)
  have hLQ : HoldsL α t d Q (E.subtypeₗᵢ.comp J) q c ρ η := by
    refine hL1.perturb hε₁.le hM hS₁n (norm_aeval_le_blockBound hb)
      (fun p hp => hpert p (hp.trans (le_max_left _ _))) hpertc hJ ?_ ?_
    · have h1 : κ * ε₁ * (10 * (M ^ d + 2 * B)) ≤ κ * ε₁ * (36 * ((M + 2) ^ d + B + Cq + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · have h1 : κ * ε₁ * (10 * (2 * Cq + ε₁)) ≤ κ * ε₁ * (36 * ((M + 2) ^ d + B + Cq + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  -- Step 5: the form
  have hβn : formNorm (sumForm β₀ βG) ≤ (1 + δ) * formNorm βK := hβQn.le.trans hβ₀n
  refine ⟨{ K := E, d := N, T := Q.restrict hinv, e := ⟨w, self_mem_cyclicSpan⟩, isBlock := hbE,
            θ := θ, θ_pos := hθ0, θ_le_one := hθ1, μb := μb, μb_pos := hμb,
            β := restrictForm (sumForm β₀ βG) E, bal := fun x y => hβQ (x : _) (y : _) },
    rfl, rfl, J, c, hw1, hc₀, hc, hNc, ?_, hLQ.restrict hinv,
    (formNorm_restrictForm_le _ _).trans hβn, fun a b => ?_⟩
  · -- "`dim E ≥ d` because `J` is injective"
    change d ≤ N
    rw [← hb.2.1, ← hbE.2.1]
    exact LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) J.injective
  · have h1 := norm_form_sub_le (sumForm β₀ βG) (E.subtypeₗᵢ.comp J) J₁ hJ a b
    have h2 := hβ₀K a b
    have h3 : sumForm β₀ βG (J₁ a) (J₁ b) = β₀ (J₀ a) (J₀ b) := by
      change β₀ (J₀ a) (J₀ b) + βG 0 0 = _
      rw [map_zero, add_zero]
    rw [h3] at h1
    have h4 : 2 * (5 * (2 * κ * ε₁)) * formNorm (sumForm β₀ βG) ≤
        η / 5 * ((1 + δ) * formNorm βK) := by
      have h5 : 0 ≤ κ * ε₁ := by positivity
      exact mul_le_mul (by linarith) hβn (formNorm_nonneg _) (by positivity)
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (norm_nonneg a))
      (norm_nonneg b)
    change ‖sumForm β₀ βG (J a : WithLp 2 (E₀ × G)) (J b : WithLp 2 (E₀ × G)) - βK a b‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (β₀ (J₀ a) (J₀ b)) _).trans
      ((add_le_add (h1.trans h6) h2).trans_eq ?_)
    ring

end InvSubset
