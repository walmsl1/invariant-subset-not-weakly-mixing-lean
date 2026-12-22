import StatementAppendix
import InvSubset.Blocks.Hankel
import InvSubset.IH.Shift.Division

/-!
# The space `𝒲 = K ⊕ ℓ²`, the operator `𝒮`, the vectors `h_ζ`, and the model `(E₀, S₀)`

Paper labels: `sec:conversion` (Section 6), `subsec:cv-model` (Section 6.1), `eq:cv-dualbasis` (6.1),
 `eq:cv-constants` (6.2), `eq:cv-Sstar` (6.8), `eq:cv-h` (6.9), `cor:cv-model` (Corollary 6.5).

Paper (`sec_conversion.tex`), Section 6, "Notation for this section", where `(K, t, e)` is a block of
dimension `d` and `ρ > 1`:

> Since `e, te, …, t^{d-1}e` is a basis of `K` and `t^d = 0`, the kernel of `t` is spanned by
> `t^{d-1}e`. We fix a unit vector `e_*` with `ker t = ℂe_*`. [...] hence
> (6.1)  `e_*, t^*e_*, …, t^{*(d-1)}e_*` is a basis of `K`.
> [...] (6.2)  `M = max{‖t‖, ρ}`, [...]

Paper, Section 6.1:

> Let `0 < w ≤ ρ`. On `𝒲 = K ⊕ ℓ²(ℕ₀)` [...] we define the operator `𝒮` by
> `𝒮(a ⊕ x) = ta ⊕ (w⟨a, e_*⟩, ρx₀, ρx₁, …)`. Thus `𝒮(0 ⊕ x) = 0 ⊕ ρ U x`, and
> (6.8)  `‖𝒮‖ ≤ M`, `𝒮^*(a ⊕ x) = (t^*a + wx₀e_*) ⊕ ρ U^*x`.
> [...] For `0 < |ζ| < ρ` put
> (6.9)  `h_ζ = w Σ_{i<d} \bar ζ^{-i-1} t^{*i}e_* ⊕ ((\bar ζ/ρ)^j)_{j≥0} ∈ 𝒲`;
> then `𝒮^*h_ζ = \bar ζ h_ζ`.
> Now fix distinct complex numbers `ζ_1, …, ζ_L`, the *nodes*, with `0 < |ζ_k| ≤ ρ_1` for all `k`,
> where `ρ_1 < ρ`, and put `E_0 = span{h_{ζ_1}, …, h_{ζ_L}}`, `S_0 = P_{E_0}𝒮|_{E_0}`, where `P_{E_0}`
> denotes the orthogonal projection of `𝒲` onto `E_0`. We call `(E_0, S_0)` the *model* with nodes
> `ζ_1, …, ζ_L` and weight `w`. Let `z_k = ζ_k/ρ`. [...]
> Let `ȷ : K → 𝒲` be the inclusion, `ȷa = a ⊕ 0`, and let `A_0 = P_{E_0}ȷ : K → E_0`.

**Lean.**
* `CVBlock K` bundles what Section 6 fixes at its beginning: `(K, t, e)`, `d`, `e_*` (`es`) and `ρ`.
  Every block and every `ρ > 1` occur (`IsBlock.exists_cvBlock`). `Model B` adds the weight `w` and the
  nodes `ζ`. So the types show what depends on what: a constant defined for `B : CVBlock K`, such as
  `B.M` or `B.CΥ`, does not depend on `w` or on the nodes.
* `WSpace K = WithLp 2 (K × L2)` is `𝒲`; `inK` is `ȷ`, and `inL x = 0 ⊕ x`.
* (6.1): `CVBlock.span_adjoint_pow_es`, `CVBlock.linearIndependent_adjoint_pow_es`.
* `B.S w` is `𝒮`. (6.8): `CVBlock.norm_S_le`, `CVBlock.adjoint_S_apply`. `𝒮(0 ⊕ x) = 0 ⊕ ρ U x`:
  `CVBlock.S_inL`.
* `B.h w ζ` is `h_ζ`; its second component is `kvec (ζ/ρ)`. (6.9): `CVBlock.adjoint_S_h`.
* `𝔐.E₀`, `𝔐.P`, `𝔐.S₀`, `𝔐.A₀`, `𝔐.z` are `E_0`, `P_{E_0}` (onto `E_0`), `S_0`, `A_0`, `(z_k)`.

Mathlib's inner product is linear in the *second* variable, so the paper's `⟨a, e_*⟩` is `⟪e_*, a⟫_ℂ`.

**Where Lean differs from the paper** (`DEVIATIONS.md`, IH4.1 and IH4.2). The nodes satisfy
`|ζ_k| < ρ`; the number `ρ_1` enters only in the bound for `ϑ`. The step from (6.1) that is used, "if
`⟨t^i a, e_*⟩ = 0` for all `i < d`, then `a = 0`", is proved directly (`CVBlock.eq_zero_of_inner_es`),
and (6.1) is deduced from it.
-/

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul Complex.coe_smul

/-! ### What Section 6 fixes: the block, `e_*` and `ρ` -/

/-- The data fixed at the beginning of Section 6: a block `(K, t, e)` of dimension `d`, a unit vector
`e_*` (`es`) with `ker t = ℂe_*`, and a number `ρ > 1`. -/
structure CVBlock (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  t : K →L[ℂ] K
  e : K
  d : ℕ
  isBlock : IsBlock t e d
  /-- `e_*` -/
  es : K
  norm_es : ‖es‖ = 1
  ker_t : LinearMap.ker t.toLinearMap = Submodule.span ℂ {es}
  ρ : ℝ
  one_lt_ρ : 1 < ρ

/-- The space `𝒲 = K ⊕ ℓ²`, with the inner product of the Hilbert space sum. -/
abbrev WSpace (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Type _ :=
  WithLp 2 (K × L2)

section Inclusions

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem wspace_ext {u v : WSpace K} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  (WithLp.equiv 2 (K × L2)).injective (Prod.ext h1 h2)

omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
@[simp] theorem toLp_fst (a : K) (x : L2) : (WithLp.toLp 2 (a, x) : WSpace K).fst = a := rfl
omit [NormedAddCommGroup K] [InnerProductSpace ℂ K] in
@[simp] theorem toLp_snd (a : K) (x : L2) : (WithLp.toLp 2 (a, x) : WSpace K).snd = x := rfl

/-- The inclusion `ȷ : K → 𝒲`, `ȷa = a ⊕ 0`. -/
def inK : K →ₗᵢ[ℂ] WSpace K where
  toFun a := WithLp.toLp 2 (a, 0)
  map_add' a b := by apply wspace_ext <;> simp
  map_smul' c a := by apply wspace_ext <;> simp
  norm_map' a := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- The inclusion `x ↦ 0 ⊕ x` of `ℓ²` into `𝒲`. -/
def inL : L2 →ₗᵢ[ℂ] WSpace K where
  toFun x := WithLp.toLp 2 (0, x)
  map_add' a b := by apply wspace_ext <;> simp
  map_smul' c a := by apply wspace_ext <;> simp
  norm_map' a := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, WithLp.prod_norm_sq_eq_of_L2]
    simp

@[simp] theorem inK_fst (a : K) : (inK a).fst = a := rfl
@[simp] theorem inK_snd (a : K) : (inK a).snd = 0 := rfl
@[simp] theorem inL_fst (x : L2) : (inL x : WSpace K).fst = 0 := rfl
@[simp] theorem inL_snd (x : L2) : (inL x : WSpace K).snd = x := rfl

/-- `a ⊕ x = (a ⊕ 0) + (0 ⊕ x)`. -/
theorem eq_inK_add_inL (u : WSpace K) : u = inK u.fst + inL u.snd := by apply wspace_ext <;> simp

theorem wspace_inner (u v : WSpace K) : ⟪u, v⟫_ℂ = ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ :=
  WithLp.prod_inner_apply u v

theorem norm_fst_le (u : WSpace K) : ‖u.fst‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖u.snd‖]

theorem norm_snd_le (u : WSpace K) : ‖u.snd‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2]; nlinarith [sq_nonneg ‖u.fst‖]

end Inclusions

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (B : CVBlock K)

theorem ρ_pos : 0 < B.ρ := one_pos.trans B.one_lt_ρ

theorem d_pos : 0 < B.d := B.isBlock.1

theorem t_pow_d : B.t ^ B.d = 0 := B.isBlock.2.2.1

theorem t_pow_apply_eq_zero {n : ℕ} (hn : B.d ≤ n) (a : K) : (B.t ^ n) a = 0 := by
  rw [← Nat.sub_add_cancel hn, pow_add, B.t_pow_d, mul_zero, zero_apply]

@[simp] theorem t_es : B.t B.es = 0 := by
  have : B.es ∈ LinearMap.ker B.t.toLinearMap := by
    rw [B.ker_t]; exact Submodule.mem_span_singleton_self _
  exact this

/-- `M = max{‖t‖, ρ}`, `eq:cv-constants` (6.2). -/
def M : ℝ := max ‖B.t‖ B.ρ

theorem norm_t_le_M : ‖B.t‖ ≤ B.M := le_max_left _ _
theorem ρ_le_M : B.ρ ≤ B.M := le_max_right _ _
theorem one_lt_M : 1 < B.M := B.one_lt_ρ.trans_le B.ρ_le_M
theorem M_pos : 0 < B.M := one_pos.trans B.one_lt_M

/-- The mechanism behind `eq:cv-dualbasis` (6.1): if `⟨t^i a, e_*⟩ = 0` for all `i < d`, then `a = 0`.
For otherwise the last nonzero vector among `a, ta, …` is a nonzero multiple of `e_*`. -/
theorem eq_zero_of_inner_es {a : K} (h : ∀ i < B.d, ⟪B.es, (B.t ^ i) a⟫_ℂ = 0) : a = 0 := by
  by_contra ha
  classical
  have hex : ∃ n, (B.t ^ n) a = 0 := ⟨B.d, B.t_pow_apply_eq_zero le_rfl a⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => ha (by have := Nat.find_spec hex; rwa [h0] at this)
  have h1 : (B.t ^ m) a ≠ 0 := Nat.find_min hex (by omega)
  have h2 : B.t ((B.t ^ m) a) = 0 := by
    have := Nat.find_spec hex
    rwa [hm, pow_succ', clm_mul_apply] at this
  have hmd : m < B.d := by
    by_contra hge
    exact h1 (B.t_pow_apply_eq_zero (not_lt.1 hge) a)
  have h3 : (B.t ^ m) a ∈ Submodule.span ℂ {B.es} := by rw [← B.ker_t]; exact h2
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
  have h4 := h m hmd
  rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, B.norm_es] at h4
  apply h1
  rw [← hc, show c = 0 by simpa using h4, zero_smul]

variable [FiniteDimensional ℂ K]

theorem adjoint_pow (i : ℕ) : adjoint (B.t ^ i) = adjoint B.t ^ i := by
  rw [← star_eq_adjoint, star_pow, star_eq_adjoint]

/-- **`eq:cv-dualbasis` (6.1)**: `e_*, t^*e_*, …, t^{*(d-1)}e_*` is a basis of `K`; here, the span. -/
theorem span_adjoint_pow_es :
    Submodule.span ℂ (Set.range fun i : Fin B.d => (adjoint B.t ^ (i : ℕ)) B.es) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro a ha
  refine B.eq_zero_of_inner_es fun i hi => ?_
  have := (Submodule.mem_orthogonal _ a).1 ha _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  beta_reduce at this
  rwa [← B.adjoint_pow, adjoint_inner_left] at this

/-- **`eq:cv-dualbasis` (6.1)**: the linear independence. -/
theorem linearIndependent_adjoint_pow_es :
    LinearIndependent ℂ fun i : Fin B.d => (adjoint B.t ^ (i : ℕ)) B.es :=
  linearIndependent_of_top_le_span_of_card_eq_finrank B.span_adjoint_pow_es.ge
    (by rw [Fintype.card_fin, B.isBlock.2.1])

end CVBlock

/-- For every block there is a unit vector `e_*` with `ker t = ℂe_*` ("we fix a unit vector `e_*`"). -/
theorem IsBlock.exists_ker_eq_span {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) :
    ∃ es : K, ‖es‖ = 1 ∧ LinearMap.ker t.toLinearMap = Submodule.span ℂ {es} := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := hb.1; omega)
  set b := hb.powBasis with hbdef
  set f : K := (t ^ m) e with hf
  have hbl (i : Fin (m + 1)) : b i = (t ^ (i : ℕ)) e := hb.powBasis_apply i
  have hf0 : f ≠ 0 := by
    have := b.ne_zero (Fin.last m)
    rwa [hbl] at this
  have htb (i : Fin (m + 1)) : t (b i) = (t ^ ((i : ℕ) + 1)) e := by
    rw [hbl, pow_succ', clm_mul_apply]
  have hker : LinearMap.ker t.toLinearMap = Submodule.span ℂ {f} := by
    apply le_antisymm
    · intro a ha
      have ha' : t a = 0 := ha
      have h0 : ∀ i : Fin m, b.repr a i.castSucc = 0 := by
        have h1 : ∑ i : Fin m, b.repr a i.castSucc • b i.succ = 0 := by
          rw [← ha']
          conv_rhs => rw [← b.sum_repr a, map_sum, Fin.sum_univ_castSucc]
          rw [map_smul, htb (Fin.last m), Fin.val_last, hb.pow_apply_eq_zero le_rfl, smul_zero,
            add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, htb, hbl]; rfl
        exact Fintype.linearIndependent_iff.1
          (b.linearIndependent.comp _ (Fin.succ_injective m)) _ h1
      rw [← b.sum_repr a, Fin.sum_univ_castSucc]
      simp only [h0, zero_smul, Finset.sum_const_zero, zero_add]
      rw [hbl, Fin.val_last]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      change t ((t ^ m) e) = 0
      rw [← clm_mul_apply, ← pow_succ']
      exact hb.pow_apply_eq_zero le_rfl
  refine ⟨((‖f‖ : ℂ)⁻¹) • f, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hf0)]
  · rw [hker, Submodule.span_singleton_smul_eq]
    exact (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hf0)).isUnit

/-- Every block and every `ρ > 1` are the data of a `CVBlock`. -/
theorem IsBlock.exists_cvBlock {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ B : CVBlock K, B.t = t ∧ B.e = e ∧ B.d = d ∧ B.ρ = ρ := by
  obtain ⟨es, h1, h2⟩ := hb.exists_ker_eq_span
  exact ⟨⟨t, e, d, hb, es, h1, h2, ρ, hρ⟩, rfl, rfl, rfl, rfl⟩

/-! ### The model: data -/

/-- The data of a model over the fixed block: the weight `0 < w ≤ ρ` and distinct nodes
`ζ_1, …, ζ_L` with `0 < |ζ_k| < ρ`. -/
structure Model {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (B : CVBlock K) where
  w : ℝ
  w_pos : 0 < w
  w_le : w ≤ B.ρ
  L : ℕ
  ζ : Fin L → ℂ
  ζ_inj : Function.Injective ζ
  ζ_ne_zero : ∀ k, ζ k ≠ 0
  norm_ζ_lt : ∀ k, ‖ζ k‖ < B.ρ

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (B : CVBlock K)

/-! ### The operator `𝒮` -/

/-- The operator `𝒮(a ⊕ x) = ta ⊕ (w⟨a, e_*⟩, ρx₀, ρx₁, …)` on `𝒲 = K ⊕ ℓ²`, with weight `w`.
The second component is `w⟨a, e_*⟩𝟏 + ρ U x`. -/
def S (w : ℝ) : WSpace K →L[ℂ] WSpace K :=
  inK.toContinuousLinearMap ∘L B.t ∘L WithLp.fstL 2 ℂ K L2 +
    inL.toContinuousLinearMap ∘L
      ((w : ℂ) • (innerSL ℂ B.es).smulRight e0 ∘L WithLp.fstL 2 ℂ K L2 +
        (B.ρ : ℂ) • Sh ∘L WithLp.sndL 2 ℂ K L2)

variable (w : ℝ)

@[simp] theorem S_fst (u : WSpace K) : (B.S w u).fst = B.t u.fst := by simp [S]

@[simp] theorem S_snd (u : WSpace K) :
    (B.S w u).snd = ((w : ℂ) * ⟪B.es, u.fst⟫_ℂ) • e0 + (B.ρ : ℂ) • Sh u.snd := by
  simp [S, mul_smul]

theorem S_snd_zero (u : WSpace K) : (B.S w u).snd 0 = w * ⟪B.es, u.fst⟫_ℂ := by
  simp [lp_add_apply, lp_smul_apply]

theorem S_snd_succ (u : WSpace K) (j : ℕ) : (B.S w u).snd (j + 1) = B.ρ * u.snd j := by
  simp [lp_add_apply, lp_smul_apply]

/-- `𝒮(0 ⊕ x) = 0 ⊕ ρ U x`. -/
theorem S_inL (x : L2) : B.S w (inL x) = inL ((B.ρ : ℂ) • Sh x) := by
  apply wspace_ext <;> simp

/-- `‖ta‖² ≤ ‖t‖²(‖a‖² - |⟨a, e_*⟩|²)`, because `te_* = 0`. -/
theorem norm_t_apply_sq_le (a : K) :
    ‖B.t a‖ ^ 2 ≤ ‖B.t‖ ^ 2 * (‖a‖ ^ 2 - ‖⟪B.es, a⟫_ℂ‖ ^ 2) := by
  set c := ⟪B.es, a⟫_ℂ with hc
  have h1 : B.t (a - c • B.es) = B.t a := by simp
  have h2 : ‖a - c • B.es‖ ^ 2 = ‖a‖ ^ 2 - ‖c‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, B.norm_es, mul_one, ← inner_conj_symm a,
      ← hc, Complex.mul_conj]
    have : RCLike.re ((Complex.normSq c : ℝ) : ℂ) = ‖c‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]; exact Complex.ofReal_re _
    rw [this]; ring
  rw [← h1, ← h2, ← mul_pow]
  gcongr
  exact B.t.le_opNorm _

/-- **`eq:cv-Sstar` (6.8), first part**: `‖𝒮‖ ≤ M`. -/
theorem norm_S_le {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ B.ρ) : ‖B.S w‖ ≤ B.M := by
  refine opNorm_le_bound _ B.M_pos.le fun u => ?_
  apply le_of_sq_le_sq _ (by have := B.M_pos; positivity)
  have h0 : ⟪((w : ℂ) * ⟪B.es, u.fst⟫_ℂ) • e0, (B.ρ : ℂ) • Sh u.snd⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_e0_left, Sh_apply_zero, mul_zero, mul_zero]
  have h1 : ‖(B.S w u).snd‖ ^ 2 = w ^ 2 * ‖⟪B.es, u.fst⟫_ℂ‖ ^ 2 + B.ρ ^ 2 * ‖u.snd‖ ^ 2 := by
    rw [S_snd, @norm_add_sq ℂ, h0]
    simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e0, norm_Sh_apply,
      mul_pow, sq_abs]
    simp
  rw [WithLp.prod_norm_sq_eq_of_L2, h1, S_fst, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  have h2 := B.norm_t_apply_sq_le u.fst
  have h3 : ‖B.t‖ ^ 2 ≤ B.M ^ 2 := by gcongr; exact B.norm_t_le_M
  have h4 : B.ρ ^ 2 ≤ B.M ^ 2 := pow_le_pow_left₀ B.ρ_pos.le B.ρ_le_M 2
  have h5 : w ^ 2 ≤ B.M ^ 2 := pow_le_pow_left₀ hw0 (hw.trans B.ρ_le_M) 2
  have h6 : 0 ≤ ‖u.fst‖ ^ 2 - ‖⟪B.es, u.fst⟫_ℂ‖ ^ 2 := by
    have := norm_inner_le_norm (𝕜 := ℂ) B.es u.fst
    rw [B.norm_es, one_mul] at this
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h3 h6,
    mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖u.snd‖),
    mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖⟪B.es, u.fst⟫_ℂ‖)]

theorem norm_div_ρ_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < B.ρ) : ‖ζ / B.ρ‖ < 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg B.ρ_pos.le]
  exact (div_lt_one B.ρ_pos).2 hζ

section Adjoint

variable [FiniteDimensional ℂ K]

/-- **`eq:cv-Sstar` (6.8), second part**: `𝒮^*(a ⊕ x) = (t^*a + w x₀ e_*) ⊕ ρ U^* x`. -/
theorem adjoint_S_apply (u : WSpace K) :
    adjoint (B.S w) u =
      WithLp.toLp 2 (adjoint B.t u.fst + ((w : ℂ) * u.snd 0) • B.es,
        (B.ρ : ℂ) • adjoint Sh u.snd) := by
  refine ext_inner_left ℂ fun v => ?_
  rw [adjoint_inner_right, wspace_inner, wspace_inner, S_fst, S_snd]
  simp only [toLp_fst, toLp_snd, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_e0_left, adjoint_inner_right, map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem adjoint_S_fst (u : WSpace K) :
    (adjoint (B.S w) u).fst = adjoint B.t u.fst + ((w : ℂ) * u.snd 0) • B.es := by
  rw [adjoint_S_apply, toLp_fst]

theorem adjoint_S_snd (u : WSpace K) :
    (adjoint (B.S w) u).snd = (B.ρ : ℂ) • adjoint Sh u.snd := by
  rw [adjoint_S_apply, toLp_snd]

/-- `𝒮^* ȷ = ȷ t^*`. -/
theorem adjoint_S_inK (a : K) : adjoint (B.S w) (inK a) = inK (adjoint B.t a) := by
  rw [adjoint_S_apply]; apply wspace_ext <;> simp

/-! ### The vectors `h_ζ` -/

/-- `h_ζ = w Σ_{i<d} \bar ζ^{-i-1} t^{*i} e_* ⊕ ((\bar ζ/ρ)^j)_j`, `eq:cv-h` (6.9), for `0 < |ζ| < ρ`.
The second component is `k_{ζ/ρ}`. -/
def h (ζ : ℂ) : WSpace K :=
  WithLp.toLp 2 ((w : ℂ) • ∑ i ∈ Finset.range B.d, ((conj ζ)⁻¹ ^ (i + 1)) • (adjoint B.t ^ i) B.es,
    kvec (ζ / B.ρ))

variable {ζ : ℂ}

/-- The second component of `h_ζ` is `((\bar ζ/ρ)^j)_j`. -/
theorem h_snd_apply (hζ : ‖ζ‖ < B.ρ) (j : ℕ) : (B.h w ζ).snd j = (conj ζ / B.ρ) ^ j := by
  change kvec (ζ / B.ρ) j = _
  rw [kvec_apply (B.norm_div_ρ_lt_one hζ), map_div₀, Complex.conj_ofReal]

theorem h_ne_zero (hζ : ‖ζ‖ < B.ρ) : B.h w ζ ≠ 0 := by
  intro h0
  have h1 := B.h_snd_apply w hζ 0
  rw [h0, pow_zero] at h1
  exact zero_ne_one h1

/-- **`eq:cv-h` (6.9)**: `𝒮^* h_ζ = \bar ζ h_ζ`. -/
theorem adjoint_S_h (hζ0 : ζ ≠ 0) (hζ : ‖ζ‖ < B.ρ) :
    adjoint (B.S w) (B.h w ζ) = conj ζ • B.h w ζ := by
  have hc : conj ζ ≠ 0 := (_root_.map_ne_zero _).2 hζ0
  have hρ : (B.ρ : ℂ) ≠ 0 := by exact_mod_cast B.ρ_pos.ne'
  have h1 := B.norm_div_ρ_lt_one hζ
  have htd : (adjoint B.t ^ B.d) B.es = 0 := by
    rw [← B.adjoint_pow, B.t_pow_d, map_zero, zero_apply]
  apply wspace_ext
  · rw [adjoint_S_fst, B.h_snd_apply w hζ, pow_zero, mul_one]
    change adjoint B.t ((w : ℂ) • ∑ i ∈ Finset.range B.d, _) + _ =
      conj ζ • ((w : ℂ) • ∑ i ∈ Finset.range B.d, _)
    rw [map_smul, map_sum, smul_comm (conj ζ), ← smul_add]
    congr 1
    have h2 := Finset.sum_range_succ
      (fun i => ((conj ζ)⁻¹ ^ i) • (adjoint B.t ^ i) B.es) B.d
    rw [Finset.sum_range_succ', htd, smul_zero, add_zero, pow_zero, pow_zero, one_smul,
      clm_one_apply] at h2
    rw [Finset.smul_sum]
    calc _ = ∑ i ∈ Finset.range B.d, ((conj ζ)⁻¹ ^ (i + 1)) • (adjoint B.t ^ (i + 1)) B.es
          + B.es := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, pow_succ' (adjoint B.t), clm_mul_apply]
      _ = _ := by
          rw [h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, pow_succ', mul_inv_cancel_left₀ hc]
  · rw [adjoint_S_snd]
    change (B.ρ : ℂ) • adjoint Sh (kvec (ζ / B.ρ)) = conj ζ • kvec (ζ / B.ρ)
    rw [adjoint_Sh_kvec h1, smul_smul, map_div₀, Complex.conj_ofReal, mul_div_cancel₀ _ hρ]

end Adjoint

end CVBlock

/-! ### The model `(E₀, S₀)` -/

namespace Model

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {B : CVBlock K} (𝔐 : Model B)

/-- The operator `𝒮` of the model. -/
abbrev S : WSpace K →L[ℂ] WSpace K := B.S 𝔐.w

/-- The vectors `h_{ζ_k}`. -/
def hk (k : Fin 𝔐.L) : WSpace K := B.h 𝔐.w (𝔐.ζ k)

/-- `z_k = ζ_k/ρ`, the zeros of `Θ`. -/
def z (k : Fin 𝔐.L) : ℂ := 𝔐.ζ k / B.ρ

/-- `E₀ = span{h_{ζ_1}, …, h_{ζ_L}}`. -/
def E₀ : Submodule ℂ (WSpace K) := Submodule.span ℂ (Set.range 𝔐.hk)

instance : FiniteDimensional ℂ 𝔐.E₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- `P_{E₀}`, as an operator from `𝒲` onto `E₀`. -/
def P : WSpace K →L[ℂ] 𝔐.E₀ := 𝔐.E₀.orthogonalProjectionOnto

/-- `S₀ = P_{E₀} 𝒮|_{E₀}`. -/
def S₀ : 𝔐.E₀ →L[ℂ] 𝔐.E₀ := 𝔐.P ∘L 𝔐.S ∘L 𝔐.E₀.subtypeL

/-- `A₀ = P_{E₀} ȷ : K → E₀`. -/
def A₀ : K →L[ℂ] 𝔐.E₀ := 𝔐.P ∘L inK.toContinuousLinearMap

omit [FiniteDimensional ℂ K] in
theorem norm_z_lt (k : Fin 𝔐.L) : ‖𝔐.z k‖ < 1 := B.norm_div_ρ_lt_one (𝔐.norm_ζ_lt k)

omit [FiniteDimensional ℂ K] in
theorem z_ne_zero (k : Fin 𝔐.L) : 𝔐.z k ≠ 0 :=
  div_ne_zero (𝔐.ζ_ne_zero k) (by exact_mod_cast B.ρ_pos.ne')

omit [FiniteDimensional ℂ K] in
theorem z_inj : Function.Injective 𝔐.z := fun _ _ h =>
  𝔐.ζ_inj ((div_left_inj' (by exact_mod_cast B.ρ_pos.ne')).1 h)

omit [FiniteDimensional ℂ K] in
/-- `‖𝒮‖ ≤ M`. -/
theorem norm_S_le : ‖𝔐.S‖ ≤ B.M := B.norm_S_le 𝔐.w_pos.le 𝔐.w_le

/-- `𝒮^* h_{ζ_k} = \bar ζ_k h_{ζ_k}`. -/
theorem adjoint_S_hk (k : Fin 𝔐.L) : adjoint 𝔐.S (𝔐.hk k) = conj (𝔐.ζ k) • 𝔐.hk k :=
  B.adjoint_S_h 𝔐.w (𝔐.ζ_ne_zero k) (𝔐.norm_ζ_lt k)

theorem hk_mem (k : Fin 𝔐.L) : 𝔐.hk k ∈ 𝔐.E₀ := Submodule.subset_span ⟨k, rfl⟩

/-- `E₀` is invariant under `𝒮^*`. -/
theorem adjoint_S_mem {u : WSpace K} (hu : u ∈ 𝔐.E₀) : adjoint 𝔐.S u ∈ 𝔐.E₀ := by
  have : 𝔐.E₀ ≤ 𝔐.E₀.comap (adjoint 𝔐.S).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    change adjoint 𝔐.S (𝔐.hk k) ∈ 𝔐.E₀
    rw [adjoint_S_hk]
    exact Submodule.smul_mem _ _ (𝔐.hk_mem k)
  exact this hu

/-- `u ⊥ E₀` if and only if `⟨u, h_{ζ_k}⟩ = 0` for all `k`. -/
theorem mem_orthogonal_iff {u : WSpace K} : u ∈ 𝔐.E₀ᗮ ↔ ∀ k, ⟪𝔐.hk k, u⟫_ℂ = 0 := by
  rw [E₀, Submodule.mem_orthogonal]
  refine ⟨fun h k => h _ (Submodule.subset_span ⟨k, rfl⟩), fun h v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨k, rfl⟩ := hv; exact h k
  | zero => exact inner_zero_left _
  | add v v' _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
  | smul c v _ h1 => rw [inner_smul_left, h1, mul_zero]

end Model

end InvSubset
