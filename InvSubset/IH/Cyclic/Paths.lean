/-
InvSubset/IH/Cyclic/Paths.lean — Lemma 3.6, averaging over sequences of signs.

Paper labels: `lem:paths` (Lemma 3.6), `eq:tw-contraction` (3.11), `def:tower` (Definition 3.3),
`subsec:cyclic` (Section 3.4), `eq:tests` (3.1).

Paper (`sec_towers.tex`), Section 3.4:

  "For operators A_+, A_− on K_n put 𝒞_n(A_+,A_−) = ½ Σ_± (W_n^±)^*A_±W_n^±, an operator on K_{n+1}; it is
   the operator that occurs in (H4). The map 𝒞_n is linear, and
     (3.11)  ‖𝒞_n(A_+,A_−)‖ ≤ max{‖A_+‖, ‖A_−‖}."

  "Lemma 3.6 (averaging over sequences of signs). Let n_1 ≤ N be levels of a tower. For a sequence of signs
   ω = (ω_{n_1},…,ω_{N−1}) ∈ {+,−}^{N−n_1} put W_ω = W_{n_1}^{ω_{n_1}} ⋯ W_{N−1}^{ω_{N−1}} : K_N → K_{n_1} (the
   identity if N = n_1), and write 𝔼 for the average over the 2^{N−n_1} sequences ω.
   (a) W_ωV_{N,n_1} = I for every ω, and 𝔼‖W_ωz‖² ≤ ‖z‖² for every z ∈ K_N.
   (b) For every family (p_ω)_ω of tests in 𝒯_{n_1} there is a test p ∈ 𝒯_N with
       ‖p(T_N) − 𝔼[W_ω^*p_ω(T_{n_1})W_ω]‖ ≤ Σ_{j=n_1+1}^N ν_j."

Lean:
* `N = n₁ + k`. `Signs k` is the type of sequences of signs of length `k`; as in the paper's proof a sequence of
  length `k+1` is a pair `(ω, σ)`, where `σ` is its last entry (`true` is `+`). `avg 𝕜 k f` is `𝔼 f`.
* `HTower.Wsgn n σ` is `W_n^σ`, `HTower.Wpath n₁ k ω` is `W_ω`, `HTower.Cavg n` is `𝒞_n`, and `HTower.pathOp n₁ k p`
  is `𝔼[W_ω^*p_ω(T_{n₁})W_ω]`.
* `card_Signs` (there are `2^k` sequences) and the example after `Wpath` (the order of the factors) check the encoding.
* (3.11) is `norm_Cavg_le`; (a) is `Wpath_Vmn` and `avg_norm_sq_le`; (b) is `exists_test_pathOp`.
The proof is the paper's, by induction on `k`.
-/
import InvSubset.IH.Tower.Limit

open Polynomial Filter Topology Module ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Sequences of signs -/

/-- Sequences of signs of length `k`; one of length `k+1` is a pair `(ω, σ)`, `σ` its last entry. -/
def Signs : ℕ → Type
  | 0 => Unit
  | k + 1 => Signs k × Bool

instance instFintypeSigns : ∀ k, Fintype (Signs k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => letI := instFintypeSigns k; inferInstanceAs (Fintype (Signs k × Bool))

/-- There are `2^k` sequences of signs of length `k`, so the factor in `avg` is one over their number. -/
lemma card_Signs (k : ℕ) : Fintype.card (Signs k) = 2 ^ k := by
  induction k with
  | zero => exact Fintype.card_unit
  | succ k ih =>
    have h : Fintype.card (Signs (k + 1)) = Fintype.card (Signs k) * Fintype.card Bool :=
      Fintype.card_prod _ _
    rw [h, ih, Fintype.card_bool, pow_succ]

section Avg

variable {𝕜 F : Type*} [Field 𝕜] [AddCommGroup F] [Module 𝕜 F]

/-- The average over the `2^k` sequences of signs of length `k`. -/
def avg (𝕜 : Type*) {F : Type*} [Field 𝕜] [AddCommGroup F] [Module 𝕜 F] (k : ℕ) (f : Signs k → F) : F :=
  ((2 : 𝕜) ^ k)⁻¹ • ∑ ω, f ω

lemma avg_zero (f : Signs 0 → F) : avg 𝕜 0 f = f () := by
  have : (∑ ω : Signs 0, f ω) = f () := Fintype.sum_unique (ι := Unit) f
  rw [avg, this, pow_zero, inv_one, one_smul]

lemma avg_succ (k : ℕ) (f : Signs (k + 1) → F) :
    avg 𝕜 (k + 1) f =
      (2 : 𝕜)⁻¹ • (avg 𝕜 k (fun ω => f (ω, true)) + avg 𝕜 k (fun ω => f (ω, false))) := by
  have h : (∑ ω : Signs (k + 1), f ω) = ∑ ω : Signs k, (f (ω, true) + f (ω, false)) := by
    have := Fintype.sum_prod_type (f := fun x : Signs k × Bool => f x)
    refine this.trans (Finset.sum_congr rfl fun ω _ => ?_)
    exact Fintype.sum_bool _
  rw [avg, h, Finset.sum_add_distrib, avg, avg, ← smul_add, smul_smul, pow_succ', mul_inv]

lemma avg_mono {k : ℕ} {f g : Signs k → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg ℝ k f ≤ avg ℝ k g := by
  simp only [avg, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

lemma avg_const (k : ℕ) (c : ℝ) : avg ℝ k (fun _ => c) = c := by
  induction k with
  | zero => rw [avg_zero]
  | succ k ih => rw [avg_succ, ih, smul_eq_mul]; ring

lemma avg_lin (k : ℕ) (μ : ℝ) (f g : Signs k → ℝ) :
    avg ℝ k (fun ω => μ * (1 - 16 * f ω - 16 * g ω)) =
      μ * (1 - 16 * avg ℝ k f - 16 * avg ℝ k g) := by
  have h1 := avg_const k 1
  simp only [avg, smul_eq_mul] at h1 ⊢
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  linear_combination μ * h1

end Avg

namespace HTower

variable (𝔗 : HTower)

/-- `W_n^σ` -/
def Wsgn (n : ℕ) (σ : Bool) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K n := if σ then 𝔗.Wp n else 𝔗.Wm n

/-- `W_ω = W_{n₁}^{ω_{n₁}} ⋯ W_{N−1}^{ω_{N−1}}`, `N = n₁ + k`. -/
def Wpath (n₁ : ℕ) : ∀ k, Signs k → (𝔗.K (n₁ + k) →L[ℂ] 𝔗.K n₁)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, ω => Wpath n₁ k ω.1 ∘L 𝔗.Wsgn (n₁ + k) ω.2

/-- The order of the factors, for a sequence `(a, b, c)`: `W_ω = W_n^a W_{n+1}^b W_{n+2}^c`. -/
example (n : ℕ) (a b c : Bool) (v : 𝔗.K (n + 3)) :
    𝔗.Wpath n 3 ((((), a), b), c) v = 𝔗.Wsgn n a (𝔗.Wsgn (n + 1) b (𝔗.Wsgn (n + 2) c v)) := rfl

lemma Wsgn_V (n : ℕ) (σ : Bool) (v : 𝔗.K n) : 𝔗.Wsgn n σ (𝔗.V n v) = v := by
  cases σ
  · exact 𝔗.H3_Wm n v
  · exact 𝔗.H3_Wp n v

/-- Lemma 3.6(a), first half. -/
lemma Wpath_Vmn (n₁ k : ℕ) (ω : Signs k) (v : 𝔗.K n₁) :
    𝔗.Wpath n₁ k ω (𝔗.Vmn (Nat.le_add_right n₁ k) v) = v := by
  induction k with
  | zero => exact 𝔗.Vmn_self v
  | succ k ih =>
    show 𝔗.Wpath n₁ k ω.1 (𝔗.Wsgn (n₁ + k) ω.2 (𝔗.Vmn _ v)) = v
    have := 𝔗.Vmn_succ (Nat.le_add_right n₁ k) v
    erw [this, Wsgn_V]
    exact ih ω.1

/-- Lemma 3.6(a), second half: `𝔼‖W_ω z‖² ≤ ‖z‖²`. -/
lemma avg_norm_sq_le (n₁ k : ℕ) (z : 𝔗.K (n₁ + k)) :
    avg ℝ k (fun ω => ‖𝔗.Wpath n₁ k ω z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  induction k with
  | zero => rw [avg_zero]; exact le_rfl
  | succ k ih =>
    rw [avg_succ]
    have h1 := ih (𝔗.Wp (n₁ + k) z)
    have h2 := ih (𝔗.Wm (n₁ + k) z)
    have h3 := 𝔗.H3_bessel (n₁ + k) z
    rw [smul_eq_mul]
    refine le_trans ?_ h3
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)

/-- `𝒞_n(A₊, A₋) = ½ Σ_± (W_n^±)^* A_± W_n^±`. -/
def Cavg (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint (𝔗.Wp n) ∘L Ap ∘L 𝔗.Wp n +
    ContinuousLinearMap.adjoint (𝔗.Wm n) ∘L Am ∘L 𝔗.Wm n)

lemma inner_Cavg (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.Cavg n Ap Am v⟫_ℂ =
      (1 / 2 : ℂ) * (⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ + ⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ) := by
  simp only [Cavg, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]

/-- `½(‖W⁺v‖‖W⁺w‖ + ‖W⁻v‖‖W⁻w‖) ≤ ‖v‖‖w‖`, from (H3) and Cauchy–Schwarz. -/
lemma half_mul_le (n : ℕ) (v w : 𝔗.K (n + 1)) :
    (‖𝔗.Wp n v‖ * ‖𝔗.Wp n w‖ + ‖𝔗.Wm n v‖ * ‖𝔗.Wm n w‖) / 2 ≤ ‖v‖ * ‖w‖ := by
  have hv := 𝔗.H3_bessel n v
  have hw := 𝔗.H3_bessel n w
  set a := ‖𝔗.Wp n v‖
  set b := ‖𝔗.Wm n v‖
  set c := ‖𝔗.Wp n w‖
  set d := ‖𝔗.Wm n w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ((a * c + b * d) / 2) ^ 2 ≤ ((a ^ 2 + b ^ 2) / 2) * ((c ^ 2 + d ^ 2) / 2) := by
        nlinarith [sq_nonneg (a * d - b * c)]
    _ ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul hv hw (by positivity) (by positivity)
    _ = (‖v‖ * ‖w‖) ^ 2 := by ring

/-- (3.11): `‖𝒞_n(A₊, A₋)‖ ≤ max{‖A₊‖, ‖A₋‖}`. -/
lemma norm_Cavg_le (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) :
    ‖𝔗.Cavg n Ap Am‖ ≤ max ‖Ap‖ ‖Am‖ := by
  set M := max ‖Ap‖ ‖Am‖ with hM
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
  by_cases h0 : 𝔗.Cavg n Ap Am v = 0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖𝔗.Cavg n Ap Am v‖ := norm_pos_iff.2 h0
  set w := 𝔗.Cavg n Ap Am v with hw
  have h1 : ‖w‖ ^ 2 ≤ M * (‖v‖ * ‖w‖) := by
    have h2 : (‖w‖ : ℝ) ^ 2 = ‖⟪w, 𝔗.Cavg n Ap Am v⟫_ℂ‖ := by
      rw [← hw, inner_self_eq_norm_sq_to_K]; simp
    rw [h2, 𝔗.inner_Cavg]
    have h3 : ‖⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ‖ ≤ M * (‖𝔗.Wp n v‖ * ‖𝔗.Wp n w‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (Ap.le_opNorm (𝔗.Wp n v)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖Ap‖ ‖Am‖) (norm_nonneg _))
      nlinarith [norm_nonneg (𝔗.Wp n w)]
    have h4 : ‖⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ‖ ≤ M * (‖𝔗.Wm n v‖ * ‖𝔗.Wm n w‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := (Am.le_opNorm (𝔗.Wm n v)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖Ap‖ ‖Am‖) (norm_nonneg _))
      nlinarith [norm_nonneg (𝔗.Wm n w)]
    have h5 := 𝔗.half_mul_le n v w
    rw [norm_mul]
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h6]
    have h7 := norm_add_le ⟪𝔗.Wp n w, Ap (𝔗.Wp n v)⟫_ℂ ⟪𝔗.Wm n w, Am (𝔗.Wm n v)⟫_ℂ
    nlinarith [mul_le_mul_of_nonneg_left h5 hM0]
  have : ‖w‖ * ‖w‖ ≤ (M * ‖v‖) * ‖w‖ := by nlinarith
  exact le_of_mul_le_mul_right this hpos

lemma Cavg_sub (n : ℕ) (Ap Am Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.Cavg n Ap Am - 𝔗.Cavg n Bp Bm = 𝔗.Cavg n (Ap - Bp) (Am - Bm) := by
  simp only [Cavg, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ← smul_sub]
  congr 1; abel

/-- The operator `𝔼[W_ω^* p_ω(T_{n₁}) W_ω]` of Lemma 3.6(b). -/
def pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X]) : 𝔗.K (n₁ + k) →L[ℂ] 𝔗.K (n₁ + k) :=
  avg ℂ k fun ω => ContinuousLinearMap.adjoint (𝔗.Wpath n₁ k ω) ∘L aeval (𝔗.T n₁) (p ω) ∘L
    𝔗.Wpath n₁ k ω

lemma inner_pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X]) (v w : 𝔗.K (n₁ + k)) :
    (⟪w, 𝔗.pathOp n₁ k p v⟫_ℂ).re =
      avg ℝ k fun ω => (⟪𝔗.Wpath n₁ k ω w, aeval (𝔗.T n₁) (p ω) (𝔗.Wpath n₁ k ω v)⟫_ℂ).re := by
  simp only [pathOp, avg, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, smul_eq_mul]
  have h : (((2 : ℂ) ^ k)⁻¹ : ℂ) = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul, Complex.re_sum]

lemma pathOp_succ (n₁ k : ℕ) (p : Signs (k + 1) → ℂ[X]) :
    𝔗.pathOp n₁ (k + 1) p =
      𝔗.Cavg (n₁ + k) (𝔗.pathOp n₁ k fun ω => p (ω, true)) (𝔗.pathOp n₁ k fun ω => p (ω, false)) := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  refine Eq.trans ?_ (𝔗.inner_Cavg (n₁ + k) _ _ v w).symm
  rw [pathOp, avg_succ]
  simp only [pathOp, avg, smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_sum,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right, one_div]
  rfl

/-- **Lemma 3.6(b)**. -/
theorem exists_test_pathOp (n₁ k : ℕ) (p : Signs k → ℂ[X])
    (hp : ∀ ω, p ω ∈ Tests (𝔗.T n₁) (𝔗.d n₁) (𝔗.θ n₁)) :
    ∃ g ∈ Tests (𝔗.T (n₁ + k)) (𝔗.d (n₁ + k)) (𝔗.θ (n₁ + k)),
      ‖aeval (𝔗.T (n₁ + k)) g - 𝔗.pathOp n₁ k p‖ ≤ ∑ j ∈ Finset.Ico (n₁ + 1) (n₁ + k + 1), 𝔗.ν j := by
  induction k with
  | zero =>
    refine ⟨p (), hp (), ?_⟩
    have : 𝔗.pathOp n₁ 0 p = aeval (𝔗.T n₁) (p ()) := by
      rw [pathOp, avg_zero]
      refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [this]
    simp
  | succ k ih =>
    obtain ⟨gp, hgp, hp1⟩ := ih (fun ω => p (ω, true)) fun ω => hp _
    obtain ⟨gm, hgm, hm1⟩ := ih (fun ω => p (ω, false)) fun ω => hp _
    obtain ⟨g, hg, h1⟩ := 𝔗.H4 (n₁ + k) gp gm hgp hgm
    refine ⟨g, hg, ?_⟩
    have h2 : ‖𝔗.Cavg (n₁ + k) (aeval (𝔗.T (n₁ + k)) gp) (aeval (𝔗.T (n₁ + k)) gm) -
        𝔗.pathOp n₁ (k + 1) p‖ ≤ ∑ j ∈ Finset.Ico (n₁ + 1) (n₁ + k + 1), 𝔗.ν j := by
      rw [pathOp_succ, Cavg_sub]
      exact (𝔗.norm_Cavg_le _ _ _).trans (max_le hp1 hm1)
    rw [show n₁ + (k + 1) + 1 = (n₁ + k + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h3 := norm_sub_le_norm_sub_add_norm_sub (aeval (𝔗.T (n₁ + (k + 1))) g)
      (𝔗.Cavg (n₁ + k) (aeval (𝔗.T (n₁ + k)) gp) (aeval (𝔗.T (n₁ + k)) gm)) (𝔗.pathOp n₁ (k + 1) p)
    have h1' : ‖aeval (𝔗.T (n₁ + (k + 1))) g - 𝔗.Cavg (n₁ + k) (aeval (𝔗.T (n₁ + k)) gp)
        (aeval (𝔗.T (n₁ + k)) gm)‖ ≤ 𝔗.ν (n₁ + k + 1) := h1
    linarith

end HTower

end InvSubset
