import InvSubset.IH.Model.Form
import InvSubset.IH.Nodes.Roots
import InvSubset.IH.Tower.Basic

/-!
# The choice of the nodes (Corollary 6.5)

Paper labels: `subsec:cv-nodes` (Section 6.3), `cor:cv-model` (Corollary 6.5), `eq:cv-disc` (6.15),
 `eq:cv-weight` (6.16), `lem:cv-roots` (Lemma 6.4), `prop:cv-model` (Proposition 6.2),
 `thm:cv-modelform` (Theorem 6.3), `eq:cv-vartheta` (6.10), `eq:cv-Delta` (6.12),
 `thm:conversion-form` (Theorem 6.8).

Paper (`sec_conversion.tex`), Section 6.3, where `(K, t, e)` is a block of dimension `d`, `ρ > 1`,
`M = max{‖t‖, ρ}`, `0 < α < 1/2` and `f(z) = (1-α) + αz`:

> **Corollary 6.5.** Let `β_K` be a bilinear form on `K` which is balanced for `t`, `q` a polynomial with
> `q(1) ≠ 0`, `c_0 ≥ 0` an integer, and `η, δ, ε > 0`. Then there are a weight `w ∈ (0, ρ]`, an integer
> `c ≥ max{c_0, 1}`, and distinct solutions `ζ_1, …, ζ_L` of the equation `f(ζ)^c = q(ζ)` with
> (6.15)  `|ζ_k - 1| < min{(ρ-1)/2, 1/2}`  `(k = 1, …, L)`,
> such that `Δ ≤ 1/2` and such that the model `(E_0, S_0)` with these nodes and this weight, the isometry
> `Ĵ` of Theorem 6.3(d), and the form `β̂` of Theorem 6.3(b) have the following properties.
> (i) `S_0` is diagonalizable, its eigenvalues are the `L = dim E_0` distinct numbers `ζ_k`, `‖S_0‖ ≤ M`,
>     and `f(S_0)^c = q(S_0)`.
> (ii) (L1)–(L4) hold for `(S_0, Ĵ, c)` with `η`.
> (iii) `β̂` is balanced for `S_0`, `‖β̂‖ ≤ (1+δ)‖β_K‖`, and `|β̂(Ĵa, Ĵb) - β_K(a,b)| ≤ ε‖a‖‖b‖` for all
>     `a, b ∈ K`.

and in the proof, with `d_* = max{d, deg q}`:

> (6.16)  `w = min{ρ, ρ^d/‖Υ‖, η/(2√d_* M^{d_*-1} max{1, |q|₁})}`.

**Lean.**
* `B.dStar q` is `d_*`, and `B.weight q η` is the `w` of (6.16).
* `CVBlock.exists_model_ϑ_le`: for every weight `w ∈ (0, ρ]`, every `κ > 0` and every `c_0` there are an
  integer `c ≥ max{c_0, 1}` and a model with this weight, with nodes as in the corollary and with `ϑ ≤ κ`.
  This is "by (6.10) `ϑ → 0` as `c → ∞`".
* (i): `Model.aeval_S₀_congr` gives `f(S_0)^c = q(S_0)`. The rest of (i) holds for every model:
  `Model.exists_basis_eigenvectors`, `Model.finrank_E₀`, `Model.norm_S₀_le`.
* (ii): the four estimates for `deg p ≤ d_*` are `Model.norm_aeval_S₀_comp_isometry_sub_le`,
  `Model.norm_adjoint_aeval_S₀_comp_isometry_sub_le`, `Model.norm_aeval_S₀_le_of_natDegree_le` and
  `Model.norm_aeval_S₀_sub_le`. The first two come from `norm_comp_sub_comp_le` and the last from
  `norm_sub_comp_adjoint_le`, which are about operators between any two spaces. `Model.holdsL` is (L1)–(L4)
  under the condition at the end of (ii).
* (iii): `Model.formNorm_βhat_le_mul` and `Model.norm_βhat_isometry_sub_le_mul`. That `β̂` is balanced for
  `S_0` holds for every model (`Model.βhat_isBalanced`).
* **`exists_model`** is Corollary 6.5. **`model_form`** is the part of it that the proof of Theorem 6.8 uses, for
  a block `(K, t, e)`. The weight, `Δ` and the construction of `(E_0, S_0)` are left out there, because that proof
  does not use them; `M = max{‖t‖, ρ}` is written out.

**Where Lean differs from the paper** (`DEVIATIONS.md`, IH6.4 to IH6.7). The clauses of the corollary that
hold for every model are not repeated in `exists_model`. "For all large `c`" is replaced by a bound for `ϑ`:
each condition at the end of (ii) and (iii) has the form `Aϑ ≤ b` with numbers `A ≥ 0` and `b > 0` which do not
depend on the nodes, and `ϑ` is taken below the smallest of the five numbers `b/(A+1)`.
-/

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul Complex.coe_smul

/-! ### Two general estimates -/

section General

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- `XJ - JT = X(J - A) + (XA - AT) - (J - A)T`: the change from `A_0` to `Ĵ` in (ii). -/
theorem norm_comp_sub_comp_le {X : E →L[ℂ] E} {T : K →L[ℂ] K} {J A : K →L[ℂ] E} {C m s : ℝ}
    (hX : ‖X‖ ≤ C) (hT : ‖T‖ ≤ C) (hJ : ‖J - A‖ ≤ s) (hA : ‖X ∘L A - A ∘L T‖ ≤ m) :
    ‖X ∘L J - J ∘L T‖ ≤ m + 2 * s * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hX
  have hs : 0 ≤ s := (norm_nonneg _).trans hJ
  have h1 : X ∘L J - J ∘L T = X ∘L (J - A) + (X ∘L A - A ∘L T) - (J - A) ∘L T := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
  rw [h1]
  calc _ ≤ C * s + m + s * C := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hA)) ?_)
        · exact (opNorm_comp_le _ _).trans (by gcongr)
        · exact (opNorm_comp_le _ _).trans (by gcongr)
    _ = _ := by ring

/-- `(X - JTJ^*)(Ja + u) = (XJ - JT)a + Xu` for `u ⊥ JK`, for an isometry `J`; so
`‖X - JTJ^*‖ ≤ C₁ + C₂` if `‖XJ - JT‖ ≤ C₁` and `‖Xu‖ ≤ C₂‖u‖` for all `u ⊥ JK`. -/
theorem norm_sub_comp_adjoint_le [CompleteSpace K] [CompleteSpace E] {X : E →L[ℂ] E}
    {T : K →L[ℂ] K} {J : K →ₗᵢ[ℂ] E} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h₁ : ‖X ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T‖ ≤ C₁)
    (h₂ : ∀ u : E, (∀ a, ⟪J a, u⟫_ℂ = 0) → ‖X u‖ ≤ C₂ * ‖u‖) :
    ‖X - J.toContinuousLinearMap ∘L T ∘L adjoint J.toContinuousLinearMap‖ ≤ C₁ + C₂ := by
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans h₁
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  -- `x = Ja + u` with `a = J^*x` and `u ⊥ JK`
  obtain ⟨a, ha⟩ : ∃ a, a = adjoint J.toContinuousLinearMap x := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x - J a := ⟨_, rfl⟩
  have horth (b : K) : ⟪J b, u⟫_ℂ = 0 := by
    have h1 : ⟪J b, x⟫_ℂ = ⟪b, a⟫_ℂ := by
      rw [ha]; exact (adjoint_inner_right J.toContinuousLinearMap b x).symm
    rw [hu, inner_sub_right, h1, J.inner_map_map, sub_self]
  have hxa : x = J a + u := by rw [hu]; abel
  have hpy : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [hxa, @norm_add_sq ℂ, horth, J.norm_map]; simp
  have hna : ‖a‖ ≤ ‖x‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖u‖]) (norm_nonneg _)
  have hnu : ‖u‖ ≤ ‖x‖ := le_of_sq_le_sq (by nlinarith [sq_nonneg ‖a‖]) (norm_nonneg _)
  have h3 : (X - J.toContinuousLinearMap ∘L T ∘L adjoint J.toContinuousLinearMap) x =
      (X ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L T) a + X u := by
    have h4 : X x = X (J a) + X u := by rw [← map_add, ← hxa]
    change X x - J (T (adjoint J.toContinuousLinearMap x)) = X (J a) - J (T a) + X u
    rw [h4, ← ha]; abel
  rw [h3, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (le_of_opNorm_le _ h₁ a).trans (by gcongr)
  · exact (h₂ u horth).trans (by gcongr)

end General

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (B : CVBlock K)

/-! ### The weight -/

/-- `d_* = max{d, deg q}`. -/
def dStar (q : ℂ[X]) : ℕ := max B.d q.natDegree

theorem dStar_pos (q : ℂ[X]) : 0 < B.dStar q := B.d_pos.trans_le (le_max_left _ _)

/-- `ς_p ≤ √n M^{n-1}|p|₁` if `deg p ≤ n`; used with `n = d_*`. -/
theorem ς_le {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) : B.ς p ≤ √n * B.M ^ (n - 1) * l1 p := by
  have hM := B.one_lt_M
  simp only [ς, mul_assoc]
  rw [← mul_assoc (√(n : ℝ))]
  refine sum_norm_coeff_mul_le p fun j hj => ?_
  have hjn : j ≤ n := hj.trans hp
  gcongr
  exact hM.le

/-- If `‖A‖ ≤ M`, then `‖p(A)‖ ≤ M^n|p|₁` for `deg p ≤ n`. -/
theorem norm_aeval_le_M_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} (hA : ‖A‖ ≤ B.M) {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    ‖aeval A p‖ ≤ B.M ^ n * l1 p := by
  refine (norm_aeval_le_l1_mul_max A hp).trans ?_
  rw [mul_comm]
  have := l1_nonneg' p
  gcongr
  exact max_le B.one_lt_M.le hA

variable [FiniteDimensional ℂ K]

/-- `‖Υ‖ > 0`, because `Υ` is injective and `K ≠ 0`. -/
theorem norm_Υ_pos : 0 < ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h1 : B.Υ B.es = 0 := DFunLike.congr_fun h B.es
  have h2 : B.es = 0 := by simpa using h1
  have h3 := B.norm_es
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

/-- The weight of `eq:cv-weight` (6.16),
`w = min{ρ, ρ^d/‖Υ‖, η/(2√d_* M^{d_*-1} max{1, |q|₁})}`. It does not depend on the nodes. -/
def weight (q : ℂ[X]) (η : ℝ) : ℝ :=
  min B.ρ (min (B.ρ ^ B.d / ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖)
    (η / (2 * √(B.dStar q) * B.M ^ (B.dStar q - 1) * max 1 (l1 q))))

theorem weight_pos (q : ℂ[X]) {η : ℝ} (hη : 0 < η) : 0 < B.weight q η := by
  have h1 := B.ρ_pos
  have h2 := B.norm_Υ_pos
  have h3 := B.M_pos
  have h4 : (0 : ℝ) < B.dStar q := by exact_mod_cast B.dStar_pos q
  have h5 : 0 < max 1 (l1 q) := lt_max_of_lt_left one_pos
  exact lt_min h1 (lt_min (by positivity) (by positivity))

theorem weight_le_ρ (q : ℂ[X]) (η : ℝ) : B.weight q η ≤ B.ρ := min_le_left _ _

theorem weight_le_div (q : ℂ[X]) (η : ℝ) :
    B.weight q η ≤ B.ρ ^ B.d / ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- "By (6.16) the term with `w` contributes at most `η/2`." -/
theorem weight_mul_le (q : ℂ[X]) (η : ℝ) :
    B.weight q η * √(B.dStar q) * B.M ^ (B.dStar q - 1) * max 1 (l1 q) ≤ η / 2 := by
  have h3 := B.M_pos
  have h4 : (0 : ℝ) < B.dStar q := by exact_mod_cast B.dStar_pos q
  have h5 : 0 < max 1 (l1 q) := lt_max_of_lt_left one_pos
  have h := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _) : B.weight q η ≤ _)
  refine le_of_mul_le_mul_left ?_ (two_pos : (0 : ℝ) < 2)
  calc _ = B.weight q η * (2 * √(B.dStar q) * B.M ^ (B.dStar q - 1) * max 1 (l1 q)) := by ring
    _ ≤ η := h
    _ = _ := by ring

/-! ### The nodes -/

omit [FiniteDimensional ℂ K] in
/-- **The choice of `c` and of the nodes in Corollary 6.5.** For every weight `w ∈ (0, ρ]`, every `κ > 0`
and every `c₀` there are an integer `c ≥ max{c₀, 1}` and a model of weight `w` whose nodes are solutions of
`f(ζ)^c = q(ζ)` with `eq:cv-disc` (6.15), and with `ϑ ≤ κ`. -/
theorem exists_model_ϑ_le {α : ℝ} (hα : 0 < α) (q : ℂ[X]) (hq : q.eval 1 ≠ 0) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ B.ρ) {κ : ℝ} (hκ : 0 < κ) (c₀ : ℕ) :
    ∃ (𝔐 : Model B) (c : ℕ), 𝔐.w = w ∧ c₀ ≤ c ∧ 1 ≤ c ∧
      (∀ k, ‖𝔐.ζ k - 1‖ < min ((B.ρ - 1) / 2) (1 / 2)) ∧
      (∀ k, (fPoly α).eval (𝔐.ζ k) ^ c = q.eval (𝔐.ζ k)) ∧ 𝔐.ϑ ≤ κ := by
  have hρ := B.one_lt_ρ
  obtain ⟨b, hb, c₁, hZ⟩ := exists_many_roots hα q hq
    (s := min ((B.ρ - 1) / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
  -- `r = (ρ + 2ρ₁)/(2ρ + ρ₁)` with `ρ₁ = (ρ+1)/2`
  set ρ₁ : ℝ := (B.ρ + 1) / 2 with hρ₁
  set r : ℝ := (B.ρ + 2 * ρ₁) / (2 * B.ρ + ρ₁) with hr
  have hr0 : 0 ≤ r := by rw [hr, hρ₁]; exact div_nonneg (by linarith) (by linarith)
  have hr1 : r < 1 := by rw [hr, hρ₁, div_lt_one (by linarith)]; linarith
  have hD : (0 : ℝ) < B.d * 2 ^ B.d := by
    have : (0 : ℝ) < B.d := by exact_mod_cast B.d_pos
    positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hκ hD) hr1
  obtain ⟨m, hm⟩ := exists_nat_ge (n / b)
  obtain ⟨c, hc⟩ : ∃ c, c = max (max c₀ 1) (max c₁ m) := ⟨_, rfl⟩
  have hc0 : c₀ ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hcc : c₁ ≤ c := by omega
  have hcm : m ≤ c := by omega
  obtain ⟨Z, hcard, hroots⟩ := hZ c hcc
  have hnZ : n ≤ Z.card := by
    have h1 : (n : ℝ) ≤ b * c := by
      rw [mul_comm, ← div_le_iff₀ hb]
      exact hm.trans (by exact_mod_cast hcm)
    exact_mod_cast h1.trans hcard
  have hmem (k : Fin Z.card) := hroots _ (Z.equivFin.symm k).2
  have hnear (ζ : ℂ) (h : ‖ζ - 1‖ < min ((B.ρ - 1) / 2) (1 / 2)) : ‖ζ‖ ≤ ρ₁ := by
    have h1 := h.trans_le (min_le_left _ _)
    have h2 : ‖ζ‖ ≤ ‖ζ - 1‖ + 1 := by simpa using norm_add_le (ζ - 1) 1
    rw [hρ₁]; linarith
  let 𝔐 : Model B :=
    { w := w
      w_pos := hw0
      w_le := hw
      L := Z.card
      ζ := fun k => (Z.equivFin.symm k : ℂ)
      ζ_inj := Subtype.val_injective.comp Z.equivFin.symm.injective
      ζ_ne_zero := fun k h0 => by
        have h1 := (hmem k).1.trans_le (min_le_right _ _)
        rw [h0] at h1
        norm_num at h1
      norm_ζ_lt := fun k => (hnear _ (hmem k).1).trans_lt (by rw [hρ₁]; linarith) }
  refine ⟨𝔐, c, rfl, hc0, hc1, fun k => (hmem k).1, fun k => ?_, ?_⟩
  · rw [eval_fPoly]; exact (hmem k).2
  · have h1 := 𝔐.ϑ_le (ρ₁ := ρ₁) (by rw [hρ₁]; linarith) (by rw [hρ₁]; linarith)
      fun k => hnear _ (hmem k).1
    refine h1.trans ?_
    calc (B.d : ℝ) * 2 ^ B.d * r ^ Z.card ≤ B.d * 2 ^ B.d * r ^ n := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one hr0 hr1.le hnZ
      _ ≤ B.d * 2 ^ B.d * (κ / (B.d * 2 ^ B.d)) := by gcongr
      _ = κ := mul_div_cancel₀ _ hD.ne'

end CVBlock

namespace Model

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {B : CVBlock K} (𝔐 : Model B)

/-! ### Corollary 6.5(i) -/

/-- "`f^c - q` vanishes at the eigenvalues of the diagonalizable operator `S_0`": two polynomials that
agree at the nodes have the same value at `S_0`. -/
theorem aeval_S₀_congr {p q : ℂ[X]} (h : ∀ k, p.eval (𝔐.ζ k) = q.eval (𝔐.ζ k)) :
    aeval 𝔐.S₀ p = aeval 𝔐.S₀ q := by
  obtain ⟨v, hv⟩ := 𝔐.exists_basis_eigenvectors
  have h1 (k) (j : ℕ) : (𝔐.S₀ ^ j) (v k) = 𝔐.ζ k ^ j • v k := by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  have h2 (k) (p : ℂ[X]) : aeval 𝔐.S₀ p (v k) = p.eval (𝔐.ζ k) • v k := by
    rw [aeval_apply_eq_sum, eval_eq_sum, Polynomial.sum_def, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [h1, smul_smul]
  have h3 : (aeval 𝔐.S₀ p : 𝔐.E₀ →L[ℂ] 𝔐.E₀).toLinearMap = (aeval 𝔐.S₀ q).toLinearMap :=
    v.ext fun k => by
      change aeval 𝔐.S₀ p (v k) = aeval 𝔐.S₀ q (v k)
      rw [h2, h2, h]
  exact ContinuousLinearMap.coe_injective h3

/-! ### Corollary 6.5(ii): the four estimates -/

variable {𝔐} {J : K →ₗᵢ[ℂ] 𝔐.E₀} {p : ℂ[X]} {n : ℕ}

/-- `‖p(S_0)Ĵ - Ĵp(t)‖ ≤ (w√n M^{n-1} + 2ΔM^n)|p|₁` for `deg p ≤ n`. -/
theorem norm_aeval_S₀_comp_isometry_sub_le (hΔ : 𝔐.Δ ≤ 1 / 2)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2) (hp : p.natDegree ≤ n) :
    ‖aeval 𝔐.S₀ p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval B.t p‖ ≤
      (𝔐.w * √n * B.M ^ (n - 1) + 2 * 𝔐.Δ * B.M ^ n) * l1 p := by
  have hw := 𝔐.w_pos
  have hΔ0 := 𝔐.Δ_nonneg
  have h1 := mul_le_mul_of_nonneg_left (B.ς_le hp) hw.le
  refine (norm_comp_sub_comp_le (B.norm_aeval_le_M_pow 𝔐.norm_S₀_le hp)
    (B.norm_aeval_le_M_pow B.norm_t_le_M hp) (hJ.trans (by nlinarith : 𝔐.Δ ^ 2 ≤ 𝔐.Δ))
    ((𝔐.norm_aeval_S₀_comp_A₀_sub_le p).trans h1)).trans_eq ?_
  ring

/-- `‖p(S_0)^*Ĵ - Ĵp(t)^*‖ ≤ 4ΔM^n|p|₁` for `deg p ≤ n`. -/
theorem norm_adjoint_aeval_S₀_comp_isometry_sub_le (hΔ : 𝔐.Δ ≤ 1 / 2)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2) (hp : p.natDegree ≤ n) :
    ‖adjoint (aeval 𝔐.S₀ p) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L adjoint (aeval B.t p)‖ ≤ 4 * 𝔐.Δ * B.M ^ n * l1 p := by
  have hM := B.M_pos
  have hΔ0 := 𝔐.Δ_nonneg
  have hl := l1_nonneg' p
  have h1 : 2 * 𝔐.Δ * l1 p * B.M ^ p.natDegree ≤ 2 * 𝔐.Δ * l1 p * B.M ^ n := by
    gcongr
    exact B.one_lt_M.le
  refine (norm_comp_sub_comp_le
    ((LinearIsometryEquiv.norm_map adjoint _).trans_le (B.norm_aeval_le_M_pow 𝔐.norm_S₀_le hp))
    ((LinearIsometryEquiv.norm_map adjoint _).trans_le (B.norm_aeval_le_M_pow B.norm_t_le_M hp))
    (hJ.trans (by nlinarith : 𝔐.Δ ^ 2 ≤ 𝔐.Δ))
    ((𝔐.norm_adjoint_aeval_S₀_comp_A₀_sub_le p).trans h1)).trans_eq ?_
  ring

/-- `‖p(S_0)‖ ≤ max{‖p(t)‖, ρ^{deg p}|p|₁} + w√n M^{n-1}|p|₁` for `deg p ≤ n`. -/
theorem norm_aeval_S₀_le_of_natDegree_le (hp : p.natDegree ≤ n) :
    ‖aeval 𝔐.S₀ p‖ ≤ max ‖aeval B.t p‖ (B.ρ ^ p.natDegree * l1 p) +
      𝔐.w * √n * B.M ^ (n - 1) * l1 p := by
  have hw := 𝔐.w_pos
  refine ((𝔐.norm_aeval_S₀_le p).1.trans (𝔐.norm_aeval_S₀_le p).2).trans ?_
  have h := mul_le_mul_of_nonneg_left (B.ς_le hp) hw.le
  linarith

/-- `‖p(S_0) - Ĵp(t)Ĵ^*‖ ≤ (ρ^{deg p} + w√n M^{n-1} + 4ΔM^n)|p|₁` for `deg p ≤ n`. -/
theorem norm_aeval_S₀_sub_le (hΔ : 𝔐.Δ ≤ 1 / 2)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2)
    (hJ' : ‖𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap‖ ≤ 2 * 𝔐.Δ)
    (hp : p.natDegree ≤ n) :
    ‖aeval 𝔐.S₀ p -
        J.toContinuousLinearMap ∘L aeval B.t p ∘L adjoint J.toContinuousLinearMap‖ ≤
      (B.ρ ^ p.natDegree + 𝔐.w * √n * B.M ^ (n - 1) + 4 * 𝔐.Δ * B.M ^ n) * l1 p := by
  have hM := B.M_pos
  have hρ := B.ρ_pos
  have hΔ0 := 𝔐.Δ_nonneg
  have hl := l1_nonneg' p
  have h1 : B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * ‖aeval 𝔐.S p‖ ≤
      B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * (B.M ^ n * l1 p) := by
    gcongr
    exact B.norm_aeval_le_M_pow 𝔐.norm_S_le hp
  have h2 (u : 𝔐.E₀) (hu : ∀ a, ⟪J a, u⟫_ℂ = 0) : ‖aeval 𝔐.S₀ p u‖ ≤
      (B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * (B.M ^ n * l1 p)) * ‖u‖ :=
    (𝔐.norm_aeval_S₀_apply_le J hJ' p hu).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg u))
  have h3 : 0 ≤ B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * (B.M ^ n * l1 p) := by positivity
  have h4 := norm_aeval_S₀_comp_isometry_sub_le hΔ hJ hp
  have h5 : (B.ρ ^ p.natDegree + 𝔐.w * √n * B.M ^ (n - 1) + 4 * 𝔐.Δ * B.M ^ n) * l1 p =
      (𝔐.w * √n * B.M ^ (n - 1) + 2 * 𝔐.Δ * B.M ^ n) * l1 p +
        (B.ρ ^ p.natDegree * l1 p + 2 * 𝔐.Δ * (B.M ^ n * l1 p)) := by ring
  rw [h5]
  exact norm_sub_comp_adjoint_le h3 h4 h2

/-- **Corollary 6.5(ii)**: (L1)–(L4) hold for `(S_0, Ĵ, c)` with `η`, if `f(S_0)^c = q(S_0)` and
`(w√d_* M^{d_*-1} + 4ΔM^{d_*}) max{1, |q|₁} ≤ η`, the condition at the end of (ii). -/
theorem holdsL {α η : ℝ} {q : ℂ[X]} {c : ℕ} (hΔ : 𝔐.Δ ≤ 1 / 2)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2)
    (hJ' : ‖𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap‖ ≤ 2 * 𝔐.Δ)
    (hfq : aeval 𝔐.S₀ (fPoly α ^ c) = aeval 𝔐.S₀ q)
    (hη : (𝔐.w * √(B.dStar q) * B.M ^ (B.dStar q - 1) + 4 * 𝔐.Δ * B.M ^ B.dStar q) *
      max 1 (l1 q) ≤ η) :
    HoldsL α B.t B.d 𝔐.S₀ J q c B.ρ η := by
  have hM := B.M_pos
  have hw := 𝔐.w_pos
  have hΔ0 := 𝔐.Δ_nonneg
  set n := B.dStar q with hn
  -- `X` is the term with `w`, `Y` the term with `Δ`
  obtain ⟨X, hX⟩ : ∃ X, X = 𝔐.w * √n * B.M ^ (n - 1) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 𝔐.Δ * B.M ^ n := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hη' : (X + 4 * Y) * max 1 (l1 q) ≤ η := by rw [hX, hY]; linarith
  have h1 : X + 4 * Y ≤ η :=
    (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans hη'
  have h2 : (X + 4 * Y) * l1 q ≤ η :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hη'
  have hdn {p : ℂ[X]} (hp : p.natDegree ≤ B.d) : p.natDegree ≤ n := hp.trans (le_max_left _ _)
  have hqn : q.natDegree ≤ n := le_max_right _ _
  have hρ {p : ℂ[X]} (hp : p.natDegree ≤ B.d) : B.ρ ^ p.natDegree ≤ B.ρ ^ B.d :=
    pow_le_pow_right₀ B.one_lt_ρ.le hp
  have hq0 := l1_nonneg' q
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · refine (norm_aeval_S₀_comp_isometry_sub_le hΔ hJ (hdn hp)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (l1_nonneg' p)
    rw [← hX]; linarith
  · refine (norm_adjoint_aeval_S₀_comp_isometry_sub_le hΔ hJ (hdn hp)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (l1_nonneg' p)
    linarith
  · refine (norm_aeval_S₀_le_of_natDegree_le (hdn hp)).trans ?_
    have hp0 := l1_nonneg' p
    refine add_le_add (max_le_max le_rfl (mul_le_mul_of_nonneg_right (hρ hp) hp0)) ?_
    refine mul_le_mul_of_nonneg_right ?_ hp0
    rw [← hX]; linarith
  · refine (norm_aeval_S₀_sub_le hΔ hJ hJ' (hdn hp)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (l1_nonneg' p)
    have := hρ hp
    rw [← hX]; linarith
  · rw [hfq]
    refine (norm_aeval_S₀_comp_isometry_sub_le hΔ hJ hqn).trans ?_
    rw [← hX, mul_assoc 2, ← hY]
    nlinarith [mul_nonneg hY0 hq0]
  · rw [hfq]
    refine (norm_adjoint_aeval_S₀_comp_isometry_sub_le hΔ hJ hqn).trans ?_
    rw [mul_assoc 4, ← hY]
    nlinarith [mul_nonneg hX0 hq0]
  · rw [hfq]
    refine (norm_aeval_S₀_le_of_natDegree_le hqn).trans ?_
    rw [← hX]
    nlinarith [mul_nonneg hY0 hq0]

/-! ### Corollary 6.5(iii) -/

variable {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ}

variable (𝔐) in
/-- `‖β̂‖ ≤ (1 + d‖Υ⁻¹‖²ρ^{2d}ϑ/w²)‖β_K‖` if `w ≤ ρ^d/‖Υ‖`. -/
theorem formNorm_βhat_le_mul (hβ : IsBalanced βK B.t)
    (hw : 𝔐.w ≤ B.ρ ^ B.d / ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖) :
    formNorm (𝔐.βhat βK) ≤ (1 + B.d * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 *
      B.ρ ^ (2 * B.d) / 𝔐.w ^ 2 * 𝔐.ϑ) * formNorm βK := by
  have hϑ := 𝔐.ϑ_pos
  have hw0 := 𝔐.w_pos
  have hρ := B.ρ_pos
  have hΥ := B.norm_Υ_pos
  have h1 : ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 ≤ B.ρ ^ (2 * B.d) / 𝔐.w ^ 2 := by
    rw [mul_comm 2, pow_mul, ← div_pow]
    gcongr
    rw [le_div_iff₀ hw0, mul_comm]
    exact (le_div_iff₀ hΥ).1 hw
  refine (𝔐.formNorm_βhat_le hβ).trans ?_
  rw [max_eq_right h1]
  calc _ ≤ formNorm βK + B.d * (‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 *
        formNorm βK) * 𝔐.ϑ * (B.ρ ^ (2 * B.d) / 𝔐.w ^ 2) := by
        gcongr
        exact B.norm_ψ'_le βK
    _ = _ := by ring

/-- `|β̂(Ĵa, Ĵb) - β_K(a,b)| ≤ (d‖Υ⁻¹‖²‖Υ‖²ϑ‖β_K‖ + 2Δ²‖β̂‖)‖a‖‖b‖`. -/
theorem norm_βhat_isometry_sub_le_mul (hβ : IsBalanced βK B.t)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2) (a b : K) :
    ‖𝔐.βhat βK (J a) (J b) - βK a b‖ ≤
      (B.d * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 *
        ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ * formNorm βK +
          2 * 𝔐.Δ ^ 2 * formNorm (𝔐.βhat βK)) * ‖a‖ * ‖b‖ := by
  have hϑ := 𝔐.ϑ_pos
  refine (𝔐.norm_βhat_isometry_sub_le hβ J hJ a b).trans ?_
  gcongr ?_ * ‖a‖ * ‖b‖
  refine add_le_add ?_ le_rfl
  calc _ ≤ B.d * (‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 * formNorm βK) *
        ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ := by
        gcongr
        exact B.norm_ψ'_le βK
    _ = _ := by ring

end Model

/-! ### Corollary 6.5 -/

/-- For `A ≥ 0` and `b > 0` there is `κ > 0` with `Aϑ ≤ b` for all `ϑ ≤ κ`, namely `κ = b/(A+1)`. -/
theorem exists_forall_mul_le {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ϑ : ℝ, 0 ≤ ϑ → ϑ ≤ κ → A * ϑ ≤ b := by
  refine ⟨b / (A + 1), by positivity, fun ϑ h0 h => ?_⟩
  have := (le_div_iff₀ (by positivity)).1 h
  linarith

/-- **Corollary 6.5** (`cor:cv-model`). The model `𝔐` contains the weight and the nodes, which are distinct;
`J` is `Ĵ`, and `𝔐.βhat βK` is `β̂`. `α < 1/2` is not used. That `S_0` is diagonalizable with the
`L = dim E_0` eigenvalues `ζ_k`, that `‖S_0‖ ≤ M` and that `β̂` is balanced for `S_0` holds for every model
(`Model.exists_basis_eigenvectors`, `Model.finrank_E₀`, `Model.norm_S₀_le`, `Model.βhat_isBalanced`). -/
theorem exists_model {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (B : CVBlock K) {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK B.t) {α : ℝ} (hα0 : 0 < α)
    (_hα1 : α < 1 / 2) (q : ℂ[X]) (hq : q.eval 1 ≠ 0) {η δ ε : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (c₀ : ℕ) :
    ∃ (𝔐 : Model B) (c : ℕ) (J : K →ₗᵢ[ℂ] 𝔐.E₀), c₀ ≤ c ∧ 1 ≤ c ∧
      (∀ k, ‖𝔐.ζ k - 1‖ < min ((B.ρ - 1) / 2) (1 / 2)) ∧
      (∀ k, (fPoly α).eval (𝔐.ζ k) ^ c = q.eval (𝔐.ζ k)) ∧
      𝔐.Δ ≤ 1 / 2 ∧ ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2 ∧
      aeval 𝔐.S₀ (fPoly α ^ c) = aeval 𝔐.S₀ q ∧
      HoldsL α B.t B.d 𝔐.S₀ J q c B.ρ η ∧
      formNorm (𝔐.βhat βK) ≤ (1 + δ) * formNorm βK ∧
      ∀ a b : K, ‖𝔐.βhat βK (J a) (J b) - βK a b‖ ≤ ε * ‖a‖ * ‖b‖ := by
  have hM := B.M_pos
  have hρ := B.ρ_pos
  have hC := B.CΥ_nonneg
  have hN := formNorm_nonneg βK
  -- the weight is chosen first; `Δ = Dϑ` with `D = C_Υ/w`
  obtain ⟨w, hw⟩ : ∃ w, w = B.weight q η := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ B.weight_pos q hη
  obtain ⟨D, hD⟩ : ∃ D, D = B.CΥ / w := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hm : 0 < max 1 (l1 q) := lt_max_of_lt_left one_pos
  -- the five conditions on `ϑ`
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_forall_mul_le hD0 (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨κ₂, hκ₂, H₂⟩ := exists_forall_mul_le
    (by positivity : 0 ≤ 4 * D * B.M ^ B.dStar q * max 1 (l1 q)) (half_pos hη)
  obtain ⟨κ₃, hκ₃, H₃⟩ := exists_forall_mul_le
    (by positivity : 0 ≤ B.d * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 *
      B.ρ ^ (2 * B.d) / w ^ 2) hδ
  obtain ⟨κ₄, hκ₄, H₄⟩ := exists_forall_mul_le
    (by positivity : 0 ≤ B.d * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 *
      ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * formNorm βK) (half_pos hε)
  obtain ⟨κ₅, hκ₅, H₅⟩ := exists_forall_mul_le
    (by positivity : 0 ≤ 2 * D * ((1 + δ) * formNorm βK)) (half_pos hε)
  obtain ⟨𝔐, c, hMw, hc0, hc1, hnear, hroots, hϑ⟩ := B.exists_model_ϑ_le hα0 q hq hw0
    (hw ▸ B.weight_le_ρ q η)
    (lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ (lt_min hκ₄ hκ₅)))) c₀
  simp only [le_min_iff] at hϑ
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hϑ
  have hϑ0 := 𝔐.ϑ_pos.le
  replace H₁ := H₁ _ hϑ0 h₁
  replace H₂ := H₂ _ hϑ0 h₂
  replace H₃ := H₃ _ hϑ0 h₃
  replace H₄ := H₄ _ hϑ0 h₄
  replace H₅ := H₅ _ hϑ0 h₅
  have hΔD : 𝔐.Δ = D * 𝔐.ϑ := by rw [Model.Δ, hMw, hD]; ring
  have hΔ : 𝔐.Δ ≤ 1 / 2 := hΔD ▸ H₁
  have hΔ0 := 𝔐.Δ_nonneg
  obtain ⟨J, hJ, hJ', -⟩ := 𝔐.exists_isometry hΔ
  -- (i)
  have hfq : aeval 𝔐.S₀ (fPoly α ^ c) = aeval 𝔐.S₀ q :=
    𝔐.aeval_S₀_congr fun k => by rw [eval_pow, hroots]
  -- (iii), the first bound
  have hβ1 : formNorm (𝔐.βhat βK) ≤ (1 + δ) * formNorm βK := by
    refine (𝔐.formNorm_βhat_le_mul hβ (hMw ▸ hw ▸ B.weight_le_div q η)).trans ?_
    rw [hMw]
    gcongr
  refine ⟨𝔐, c, J, hc0, hc1, hnear, hroots, hΔ, hJ, hfq, Model.holdsL hΔ hJ hJ' hfq ?_, hβ1,
    fun a b => ?_⟩
  -- (ii)
  · have h1 := B.weight_mul_le q η
    rw [← hw, ← hMw] at h1
    rw [add_mul, hΔD]
    linarith
  -- (iii), the second bound
  · refine (Model.norm_βhat_isometry_sub_le_mul hβ hJ a b).trans ?_
    gcongr ?_ * ‖a‖ * ‖b‖
    have hN' := formNorm_nonneg (𝔐.βhat βK)
    have h1 : 2 * 𝔐.Δ ^ 2 * formNorm (𝔐.βhat βK) ≤ 2 * 𝔐.Δ * ((1 + δ) * formNorm βK) := by
      gcongr
      nlinarith
    rw [hΔD] at h1
    rw [hΔD]
    linarith

/-- **What the proof of Theorem 6.8 uses of Corollary 6.5** (`cor:cv-model`), for a block `(K, t, e)`. -/
theorem model_form {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced βK t) {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2)
    (q : ℂ[X]) (hq : q.eval 1 ≠ 0) {ρ η δ ε : ℝ} (hρ : 1 < ρ) (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε)
    (c₀ : ℕ) :
    ∃ (E₀ : Type) (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀)
      (_ : FiniteDimensional ℂ E₀) (S₀ : E₀ →L[ℂ] E₀) (J : K →ₗᵢ[ℂ] E₀)
      (β : E₀ →ₗ[ℂ] E₀ →ₗ[ℂ] ℂ) (c L : ℕ) (ζ : Fin L → ℂ) (v : Fin L → E₀),
      c₀ ≤ c ∧ 1 ≤ c ∧
      Function.Injective ζ ∧ (∀ k, ‖ζ k - 1‖ < min ((ρ - 1) / 2) (1 / 2)) ∧
      (∀ k, (fPoly α).eval (ζ k) ^ c = q.eval (ζ k)) ∧
      finrank ℂ E₀ = L ∧ (∀ k, ‖v k‖ = 1) ∧ (∀ k, S₀ (v k) = ζ k • v k) ∧
      ‖S₀‖ ≤ max ‖t‖ ρ ∧ aeval S₀ (fPoly α ^ c) = aeval S₀ q ∧
      HoldsL α t d S₀ J q c ρ η ∧
      IsBalanced β S₀ ∧ formNorm β ≤ (1 + δ) * formNorm βK ∧
      ∀ a b : K, ‖β (J a) (J b) - βK a b‖ ≤ ε * ‖a‖ * ‖b‖ := by
  obtain ⟨B, rfl, rfl, rfl, rfl⟩ := hb.exists_cvBlock hρ
  obtain ⟨𝔐, c, J, h1', h2, h3, h4, -, -, h7, h8, h9, h10⟩ := exists_model B hβ h0 h1 q hq hη hδ hε c₀
  obtain ⟨v, hv1, hv⟩ := 𝔐.exists_unit_eigenvectors
  exact ⟨𝔐.E₀, inferInstance, inferInstance, inferInstance, 𝔐.S₀, J, 𝔐.βhat βK, c, 𝔐.L, 𝔐.ζ, v, h1',
    h2, 𝔐.ζ_inj, h3, h4, 𝔐.finrank_E₀, hv1, hv, 𝔐.norm_S₀_le, h7, h8, 𝔐.βhat_isBalanced βK, h9, h10⟩

end InvSubset
