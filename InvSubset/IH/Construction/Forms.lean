/-
InvSubset/IH/Construction/Forms.lean — the forms `β_n` (Lemma 7.1), and the statement which the proof
of Theorem 1.1 uses.

Paper labels: `lem:construction` (Lemma 7.1), `eq:formsum` (7.4), `lem:tower` (Lemma 7.2),
`subsec:construction` (Section 7.1), `thm:conversion-form` (Theorem 6.8), `lem:limitform` (Lemma 2.5),
`thm:towers` (Theorem 3.5), `thm:main` (Theorem 1.1).

Paper (`inverse_hyp.tex`):

  Lemma 7.1. "The choices (S1)–(S6) and (C1), (C2) can be made in the order listed, at every level. For every
   n ≥ 0:
   (a) β_n is balanced for T_n, and 23/28 ≤ ‖β_n‖ ≤ Π_{j<n}(1+2^{−j}) < 5.
   (b) If n ≡ 0 or 1 (mod 3), then β_{n+1}(V_na,V_nb) = β_n(a,b) for all a,b ∈ K_n. If n ≡ 2 (mod 3), then
     |β_{n+1}(V_na,V_nb) − β_n(a,b)| ≤ (2^{−n−3} + η_{n+1})‖a‖‖b‖ (a,b ∈ K_n).
   Moreover, (7.4) Σ_{n≡2 (mod 3)} (2^{−n−3} + η_{n+1}) ≤ 5/28."

  Proof: "η_{n+1} ≤ 2^{−n−1}, so the term with index n in (7.4) is at most (5/8)·2^{−n}; and
   Σ_{k≥0} 2^{−(3k+2)} = 2/7." "For the lower bound let x_j = V_{j−1}⋯V_0 1 ∈ K_j […]. These are unit vectors,
   […] |β_{n+1}(x_{n+1},x_{n+1}) − 1| ≤ Σ_{j=0}^n |β_{j+1}(V_jx_j,V_jx_j) − β_j(x_j,x_j)| ≤ 5/28."

Lean: the first sentence of Lemma 7.1 is `exists_next` (`Next.lean`) with the recursion `Params.lev`.
`Params.construction` is (a), (b) and `Params.formsum` is (7.4), for the tower `Params.tower` of Lemma 7.2.
`formErr η n` is the term with index `n` of (7.4), and `0` for `n ≢ 2`. `exists_construction` is Lemmas 7.1 and
7.2 with the choice of the targets, in one existence statement; `exists_tower_forms` is the part of it that the
proof of Theorem 1.1 uses. Differences from the paper: `DEVIATIONS.md`, IH9.6, IH9.7.
-/
import InvSubset.IH.Construction.Tower

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Two numbers -/

/-- `Π_{j<n+3}(1+2^{−j}) ≤ 5(1 − 2^{−n−2})`, by induction from `(1−x)(1+x/2) ≤ 1−x/2`. -/
lemma prod_one_add_half_pow_le (n : ℕ) :
    ∏ j ∈ Finset.range (n + 3), (1 + (1 / 2 : ℝ) ^ j) ≤ 5 * (1 - (1 / 2 : ℝ) ^ (n + 2)) := by
  induction n with
  | zero => norm_num [Finset.prod_range_succ]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, Finset.prod_range_succ]
    have hx : 0 ≤ (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have h3 : (1 / 2 : ℝ) ^ (n + 3) = (1 / 2 : ℝ) ^ (n + 2) / 2 := by rw [pow_succ]; ring
    rw [show n + 1 + 2 = n + 3 by ring, h3]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hx hx]

/-- `Π_{j<n}(1+2^{−j}) < 5`. -/
lemma prod_one_add_half_pow_lt (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) < 5 := by
  rcases lt_or_ge n 3 with h | h
  · interval_cases n <;> norm_num [Finset.prod_range_succ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 : 0 < (1 / 2 : ℝ) ^ (m + 2) := by positivity
    linarith [prod_one_add_half_pow_le m]

/-- The term with index `n` of `eq:formsum` (7.4): `2^{−n−3} + η_{n+1}` for `n ≡ 2 (mod 3)`, and `0` otherwise. -/
def formErr (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 2 then (1 / 2 : ℝ) ^ (n + 3) + η (n + 1) else 0

/-- `Σ_{n ≡ 2} (5/8)·2^{−n} = 5/28`. -/
lemma hasSum_formErr_bound :
    HasSum (fun n : ℕ => if n % 3 = 2 then 5 / 8 * (1 / 2 : ℝ) ^ n else 0) (5 / 28) := by
  have hinj : Function.Injective fun k : ℕ => 3 * k + 2 := fun a b h => by
    simp only at h; omega
  rw [← hinj.hasSum_iff]
  · have h := (hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
      (by norm_num)).mul_left (5 / 32)
    convert h using 1
    · ext k
      have : (3 * k + 2) % 3 = 2 := by omega
      simp only [Function.comp_apply, this, ite_true]
      rw [pow_add, pow_mul]
      norm_num
      ring
    · norm_num
  · intro n hn
    rw [ite_eq_right]
    exact fun h => hn ⟨n / 3, by simp only; omega⟩

/-- **`eq:formsum` (7.4)**: the errors are summable, with sum at most `5/28`, "whatever the choices are". -/
lemma formErr_sum {η : ℕ → ℝ} (hη0 : ∀ n, 0 < η (n + 1))
    (hη : ∀ n, η (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    (∀ n, 0 ≤ formErr η n) ∧ Summable (formErr η) ∧ ∑' n, formErr η n ≤ 5 / 28 := by
  have h0 : ∀ n, 0 ≤ formErr η n := fun n => by
    unfold formErr
    split_ifs
    · have := hη0 n; positivity
    · exact le_rfl
  have hle : ∀ n, formErr η n ≤ if n % 3 = 2 then 5 / 8 * (1 / 2 : ℝ) ^ n else 0 := fun n => by
    unfold formErr
    split_ifs
    · have h1 := hη n
      have h2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
      have h3 : (1 / 2 : ℝ) ^ (n + 3) = (1 / 2 : ℝ) ^ n / 8 := by rw [pow_add]; norm_num; ring
      linarith
    · exact le_rfl
  have hs := hasSum_formErr_bound
  have hsum : Summable (formErr η) := Summable.of_nonneg_of_le h0 hle hs.summable
  exact ⟨h0, hsum, (hsum.tsum_le_tsum hle hs.summable).trans_eq hs.tsum_eq⟩

/-! ### Lemma 7.1 -/

namespace Params

variable (P : Params)

/-- The forms `β_n` on the tower. -/
def forms (n : ℕ) : P.tower.K n →ₗ[ℂ] P.tower.K n →ₗ[ℂ] ℂ := (P.lev n).β

lemma forms_balanced (n : ℕ) : IsBalanced (P.forms n) (P.tower.T n) :=
  (P.lev n).bal

/-- `β_0(e_0, e_0) = 1`. -/
lemma forms_zero : P.forms 0 (P.tower.e 0) (P.tower.e 0) = 1 :=
  mul_one (1 : ℂ)

/-- `‖β_{n+1}‖ ≤ (1+2^{−n})‖β_n‖`. -/
lemma formNorm_forms_succ_le (n : ℕ) :
    formNorm (P.forms (n + 1)) ≤ (1 + (1 / 2 : ℝ) ^ n) * formNorm (P.forms n) :=
  (P.stp n).form_norm

/-- Lemma 7.1(a), upper bound: `‖β_n‖ ≤ Π_{j<n}(1+2^{−j})`. -/
lemma formNorm_forms_le (n : ℕ) :
    formNorm (P.forms n) ≤ ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]
    exact formNorm_le_of_bound (E := ℂ) (LinearMap.mul ℂ ℂ) zero_le_one fun x y => by
      rw [LinearMap.mul_apply', norm_mul, one_mul]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (P.formNorm_forms_succ_le n).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Lemma 7.1(b), first sentence. -/
lemma forms_compat_sep {n : ℕ} (hn : n % 3 ≠ 2) (a b : P.tower.K n) :
    P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) = P.forms n a b :=
  (P.stp n).form_sep hn a b

/-- Lemma 7.1(b), second sentence. -/
lemma forms_compat_conv {n : ℕ} (hn : n % 3 = 2) (a b : P.tower.K n) :
    ‖P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) - P.forms n a b‖ ≤
      ((1 / 2 : ℝ) ^ (n + 3) + P.tower.η (n + 1)) * ‖a‖ * ‖b‖ := by
  refine ((P.stp n).form_conv hn a b).trans ?_
  have hη : 0 < P.tower.η (n + 1) := P.tower.η_pos n
  -- `(1+δ_n)‖β_n‖ ≤ Π_{j≤n}(1+2^{−j}) < 5`
  have h5 : (1 + (1 / 2 : ℝ) ^ n) * formNorm (P.forms n) ≤ 5 := by
    refine (mul_le_mul_of_nonneg_left (P.formNorm_forms_le n) (by positivity)).trans ?_
    rw [mul_comm, ← Finset.prod_range_succ]
    exact (prod_one_add_half_pow_lt (n + 1)).le
  have h : (1 / 2 : ℝ) ^ (n + 3) + P.tower.η (n + 1) / 5 * (1 + (1 / 2 : ℝ) ^ n) *
      formNorm (P.forms n) ≤ (1 / 2 : ℝ) ^ (n + 3) + P.tower.η (n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h5 hη.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg a)) (norm_nonneg b)

/-- Lemma 7.1(b), both sentences, with the error `formErr`. -/
lemma forms_compat (n : ℕ) (a b : P.tower.K n) :
    ‖P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) - P.forms n a b‖ ≤
      formErr P.tower.η n * ‖a‖ * ‖b‖ := by
  by_cases hn : n % 3 = 2
  · rw [formErr, ite_eq_left hn]
    exact P.forms_compat_conv hn a b
  · rw [formErr, ite_eq_right hn, P.forms_compat_sep hn, sub_self, norm_zero, zero_mul, zero_mul]

/-- **`eq:formsum` (7.4)** for the tower `P.tower`. -/
lemma formsum : (∀ n, 0 ≤ formErr P.tower.η n) ∧ Summable (formErr P.tower.η) ∧
    ∑' n, formErr P.tower.η n ≤ 5 / 28 :=
  formErr_sum P.tower.η_pos P.tower.η_le

/-- `|β_n(x_n, x_n) − 1| ≤ Σ_{j<n}` of the errors, for `x_n = V_{n−1}⋯V_0 e_0`. -/
lemma norm_forms_sub_one_le (n : ℕ) :
    ‖P.forms n (P.tower.Vmn (Nat.zero_le n) (P.tower.e 0))
        (P.tower.Vmn (Nat.zero_le n) (P.tower.e 0)) - 1‖ ≤
      ∑ j ∈ Finset.range n, formErr P.tower.η j := by
  induction n with
  | zero => rw [HTower.Vmn_self, P.forms_zero, sub_self, norm_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [P.tower.Vmn_succ (Nat.zero_le n), Finset.sum_range_succ]
    set x := P.tower.Vmn (Nat.zero_le n) (P.tower.e 0) with hx
    have hx1 : ‖x‖ = 1 := by rw [hx, LinearIsometry.norm_map, P.tower.e_norm]
    have h := P.forms_compat n x x
    rw [hx1, mul_one, mul_one] at h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.forms n x x) 1).trans ?_
    linarith

/-- Lemma 7.1(a), lower bound: `‖β_n‖ ≥ 23/28`. -/
lemma le_formNorm_forms (n : ℕ) : 23 / 28 ≤ formNorm (P.forms n) := by
  obtain ⟨h0, hs, hle⟩ := P.formsum
  have h1 := (P.norm_forms_sub_one_le n).trans
    ((hs.sum_le_tsum (Finset.range n) fun j _ => h0 j).trans hle)
  set x := P.tower.Vmn (Nat.zero_le n) (P.tower.e 0) with hx
  have hx1 : ‖x‖ = 1 := by rw [hx, LinearIsometry.norm_map, P.tower.e_norm]
  have h2 := norm_apply_le_formNorm (P.forms n) x x
  rw [hx1, mul_one, mul_one] at h2
  have h3 := norm_sub_norm_le (1 : ℂ) (P.forms n x x)
  rw [norm_one, norm_sub_rev] at h3
  linarith

/-- **Lemma 7.1** (`lem:construction`), (a) and (b), for the tower `P.tower` of Lemma 7.2. The first sentence of
the lemma is `InvSubset.exists_next`, and (7.4) is `Params.formsum`. -/
theorem construction (n : ℕ) :
    -- (a)
    (IsBalanced (P.forms n) (P.tower.T n) ∧ 23 / 28 ≤ formNorm (P.forms n) ∧
      formNorm (P.forms n) ≤ ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) ∧
      ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) < 5) ∧
    -- (b)
    (n % 3 ≠ 2 → ∀ a b, P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) =
      P.forms n a b) ∧
    (n % 3 = 2 → ∀ a b,
      ‖P.forms (n + 1) (P.tower.V n a) (P.tower.V n b) - P.forms n a b‖ ≤
        ((1 / 2 : ℝ) ^ (n + 3) + P.tower.η (n + 1)) * ‖a‖ * ‖b‖) :=
  ⟨⟨P.forms_balanced n, P.le_formNorm_forms n, P.formNorm_forms_le n,
      prod_one_add_half_pow_lt n⟩,
    fun hn => P.forms_compat_sep hn, fun hn => P.forms_compat_conv hn⟩

end Params

/-! ### Lemmas 7.1 and 7.2 with the choice of the targets -/

/-- **Lemmas 7.1 and 7.2** (`lem:construction`, `lem:tower`), from Theorem 6.8, with the choices made before the
construction: a tower `𝔗` with `q_n`, `c_n` and (H6), where `τ_n = τ_0/(n+1)`, `η_{n+1} ≤ τ_0 2^{−n−1}` and every
`q ∈ (ℚ+iℚ)[z]` with `q(1) ≠ 0` is `q_n` for infinitely many `n ≡ 2 (mod 3)`, and bilinear forms `β_n` on `K_n` with
(a), (b) and (7.4). -/
theorem exists_construction {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1) :
    ∃ (𝔗 : HTower) (𝔠 : ConvData α 𝔗) (β : ∀ n, 𝔗.K n →ₗ[ℂ] 𝔗.K n →ₗ[ℂ] ℂ),
      (∀ n : ℕ, 𝔗.τ n = τ₀ / (n + 1)) ∧
      (∀ n, 𝔗.η (n + 1) ≤ τ₀ * (1 / 2 : ℝ) ^ (n + 1)) ∧
      (∀ n, 𝔠.q n ∈ QiTargets) ∧
      (∀ q ∈ QiTargets, {n | n % 3 = 2 ∧ 𝔠.q n = q}.Infinite) ∧
      β 0 (𝔗.e 0) (𝔗.e 0) = 1 ∧
      -- (a)
      (∀ n, IsBalanced (β n) (𝔗.T n) ∧ 23 / 28 ≤ formNorm (β n) ∧
        formNorm (β n) ≤ ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) ∧
        ∏ j ∈ Finset.range n, (1 + (1 / 2 : ℝ) ^ j) < 5) ∧
      -- (b)
      (∀ n, n % 3 ≠ 2 → ∀ a b, β (n + 1) (𝔗.V n a) (𝔗.V n b) = β n a b) ∧
      (∀ n, n % 3 = 2 → ∀ a b, ‖β (n + 1) (𝔗.V n a) (𝔗.V n b) - β n a b‖ ≤
        ((1 / 2 : ℝ) ^ (n + 3) + 𝔗.η (n + 1)) * ‖a‖ * ‖b‖) ∧
      -- (7.4)
      Summable (formErr 𝔗.η) ∧ ∑' n, formErr 𝔗.η n ≤ 5 / 28 := by
  obtain ⟨q, hqm, hqi⟩ := exists_targets
  let P : Params := ⟨α, hα0, hα1, τ₀, hτ0, hτ1, q, fun n => (hqm n).2⟩
  exact ⟨P.tower, P.convData, P.forms, fun _ => rfl, P.η_le', hqm, hqi,
    P.forms_zero, fun n => (P.construction n).1, fun n => (P.construction n).2.1,
    fun n => (P.construction n).2.2, P.formsum.2⟩

/-- **What the proof of Theorem 1.1 uses of Lemmas 7.1 and 7.2**: the forms satisfy the
hypotheses of Lemma 2.5 with the errors `err n`, and the tower those of Theorem 3.5(d). -/
theorem exists_tower_forms {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hτ0 : 0 < τ₀)
    (hτ1 : τ₀ ≤ 1) :
    ∃ (𝔗 : HTower) (𝔠 : ConvData α 𝔗) (β : ∀ n, 𝔗.K n →ₗ[ℂ] 𝔗.K n →ₗ[ℂ] ℂ) (err : ℕ → ℝ),
      𝔗.τ 0 = τ₀ ∧ 𝔗.etaTail 0 ≤ τ₀ ∧
      (∀ q ∈ QiTargets, {n | n % 3 = 2 ∧ 𝔠.q n = q}.Infinite) ∧
      (∀ n, IsBalanced (β n) (𝔗.T n)) ∧ (∀ n, formNorm (β n) ≤ 5) ∧
      (∀ n x y, ‖β (n + 1) (𝔗.V n x) (𝔗.V n y) - β n x y‖ ≤ err n * ‖x‖ * ‖y‖) ∧
      Summable err ∧ ∑' n, err n ≤ 5 / 28 ∧
      β 0 (𝔗.e 0) (𝔗.e 0) = 1 := by
  obtain ⟨q, hqm, hqi⟩ := exists_targets
  let P : Params := ⟨α, hα0, hα1, τ₀, hτ0, hτ1, q, fun n => (hqm n).2⟩
  exact ⟨P.tower, P.convData, P.forms, formErr P.tower.η, tauSeq_zero τ₀,
    P.etaTail_zero_le, hqi, P.forms_balanced,
    fun n => (P.formNorm_forms_le n).trans (prod_one_add_half_pow_lt n).le, P.forms_compat,
    P.formsum.2.1, P.formsum.2.2, P.forms_zero⟩

end InvSubset
