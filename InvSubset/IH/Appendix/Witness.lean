/-
InvSubset/IH/Appendix/Witness.lean — Theorem A.1, the vectors `w` and the polynomials `Π`.

Paper labels: `app:bcnr` (Appendix A), `thm:bw-witness` (Theorem A.1), `lem:bw-coord` (Lemma A.3),
`lem:bw-skew` (Lemma A.4), `lem:bw-hier` (Lemma A.5), `lem:bw-transport` (Lemma A.6),
`lem:bw-omega` (Lemma A.7), `eq:bw-links` (A.2), `eq:bw-v1` (A.3).

Paper (`app_bcnr.tex`):

  "Theorem A.1. Let T be the limit operator of a tower with (B1) and (B2). Let n_0 ≡ 0 (mod 3) with n_0 ≥ 3, let
   a_0 ∈ ran T_{n_0} be a unit vector, and x_0 = ι_{n_0}a_0. Let k ≥ 1, let n_1 ≡ 0 (mod 3) with n_1 ≥ n_0+3, and put
   n_j = n_1+3(j−1) for 1 ≤ j ≤ k and Π = g_{n_1}g_{n_2}⋯g_{n_k}. Then there is a vector w ∈ ℓ² with
     ‖w‖ = 2^{−k/2}, ‖Π(T)x_0 − w‖ ≤ 5u_{n_1−3}⁶|a_0|_ξ, ‖Π(T)w − x_0‖ ≤ 3u_{n_1−3}⁶|a_0|_ξ.
   Moreover u_n → 0 as n → ∞ along the separation levels. Hence for every ε > 0 there are a polynomial Π and a
   vector w with ‖Π(T)x_0‖ < ε, ‖w‖ < ε, and ‖Π(T)w − x_0‖ < ε."

  From the proof: "(iv) By Lemmas A.7 and A.4, and since λ_{n_j} ≥ 2 and 2v_j^{−6}v̂_j² ≤ (1/18)v_j⁴ by (ii),
     δ_j := ‖g_j(T)Ψ'_jV_{n_j}a_j − (1/√2)Ψ'_jJ_ja_j‖ ≤ (v_j/λ_{n_j} + 2v_j^{−6}v̂_j²)|a_j|_ξ ≤ v_j|a_j|_ξ,
     δ'_j := ‖g_j(T)ι_{n_j+1}J_jã_j − √2ι_{n_j+1}V_{n_j}ã_j‖ = (v_j/λ_{n_j})|ã_j|_ξ ≤ (v_j/2)|ã_j|_ξ."

Lean. All the vectors of the proof have the form `ι_MΦa_0`, where `Φ = comp ω` is a composite from the level `n_0` to one
level `M = n_1+3k`, with `U_n` in place of `V_n` at the levels `n` with `ω n = true`. In the paper's notation, with the
levels `n_1, …, n_k` numbered from `0`:
* `Ψ_ja_j` is the vector for `ω = {n_j, …, n_k}`, and `Ψ'_jV_{n_j}a_j` the one for `{n_{j+1}, …, n_k}`;
  `ι_{n_j}ã_j` is the vector for `{n_1, …, n_{j−1}}`, and `ι_{n_j+1}J_jã_j` the one for `{n_1, …, n_j}`. These sets are
  `signs a b`, the levels `≡ 0 (mod 3)` in `[a,b)`. The links (A.2) hold because equal sets give equal vectors.
* (iv) is `norm_g_flip_true_le` (`V_n` becomes `U_n`) and `norm_g_flip_false_le` (`U_n` becomes `V_n`), for every `ω`.
* (iii) is `xiNorm_comp_add_three_le` and `xiNorm_comp_add_three_le'`.
* The two recursions, the summation and the factor `v_1|a_1|_ξ` are `norm_prod_apply_sub_le`, `bookkeeping`, `factor_le`.
* `exists_witness` is the theorem up to "Moreover"; `u_n → 0` is `tendsto_uSeq` (`Scales.lean`); `exists_witness_lt` is the
  last sentence.
-/
import InvSubset.IH.Appendix.Skew
import InvSubset.IH.Appendix.Bookkeeping
import InvSubset.IH.Appendix.Transport

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

namespace BCNRData

variable {𝔗 : HTower} (𝔅 : BCNRData 𝔗)

/-! ### Inequality (iii): `|·|_ξ` along a composite -/

/-- **Lemma A.3(e)** along a composite: a step `U_n` keeps `|·|_ξ`. -/
lemma xiNorm_comp_succ_of_true {ω : ℕ → Bool} {m₀ n : ℕ} (h : m₀ ≤ n) (hω : ω n = true) (a : 𝔗.K m₀) :
    𝔗.xiNorm (n + 1) (𝔅.comp ω (Nat.le_succ_of_le h) a) = 𝔗.xiNorm n (𝔅.comp ω h a) := by
  rw [comp_succ _ _ h, ite_eq_left hω]
  by_cases hn : n % 3 = 2
  · rw [𝔅.U_conv hn, 𝔅.xiNorm_V_conv hn]
  · rw [𝔅.U_sep hn, SepLevel.xiNorm_Jm]

/-- **Lemma A.3(e)** along a composite: a conversion level keeps `|·|_ξ`. -/
lemma xiNorm_comp_succ_of_conv (ω : ℕ → Bool) {m₀ n : ℕ} (h : m₀ ≤ n) (hn : n % 3 = 2) (a : 𝔗.K m₀) :
    𝔗.xiNorm (n + 1) (𝔅.comp ω (Nat.le_succ_of_le h) a) = 𝔗.xiNorm n (𝔅.comp ω h a) := by
  rw [comp_succ _ _ h, 𝔅.U_conv hn, ite_self, 𝔅.xiNorm_V_conv hn]

/-- **Lemma A.3(e)** along a composite: a separation level multiplies `|·|_ξ` by at most `u_n^{−3}`. -/
lemma xiNorm_comp_succ_le (ω : ℕ → Bool) {m₀ n : ℕ} (h : m₀ ≤ n) (hn : n % 3 ≠ 2) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    𝔗.xiNorm (n + 1) (𝔅.comp ω (Nat.le_succ_of_le h) a) ≤
      ((𝔅.sep n hn).u ^ 3)⁻¹ * 𝔗.xiNorm n (𝔅.comp ω h a) := by
  cases hω : ω n with
  | true =>
    have hu := (𝔅.sep n hn).u_pos
    rw [𝔅.xiNorm_comp_succ_of_true h hω]
    exact le_mul_of_one_le_left (𝔗.xiNorm_nonneg _ _)
      ((one_le_inv₀ (by positivity)).2 (pow_le_one₀ hu.le (𝔅.sep n hn).u_lt_one.le))
  | false =>
    rw [comp_succ _ _ h, ite_eq_right (by simp [hω])]
    exact (𝔅.sep n hn).xiNorm_V_le (𝔅.comp_mem_range ω h ha)

/-- **Inequality (iii)**, first part, for any composite: `|a_{j+1}|_ξ ≤ v_j^{−3}v̂_j^{−3}|a_j|_ξ`. -/
lemma xiNorm_comp_add_three_le (ω : ℕ → Bool) {m₀ n : ℕ} (h : m₀ ≤ n) (hn : n % 3 ≠ 2)
    (hn' : (n + 1) % 3 ≠ 2) (hc : (n + 2) % 3 = 2) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    𝔗.xiNorm (n + 3) (𝔅.comp ω (by omega) a) ≤
      ((𝔅.sep n hn).u ^ 3)⁻¹ * ((𝔅.sep (n + 1) hn').u ^ 3)⁻¹ * 𝔗.xiNorm n (𝔅.comp ω h a) := by
  have hu' := (𝔅.sep (n + 1) hn').u_pos
  rw [𝔅.xiNorm_comp_succ_of_conv ω (n := n + 2) (by omega) hc]
  refine (𝔅.xiNorm_comp_succ_le ω (n := n + 1) (by omega) hn' ha).trans ?_
  rw [mul_comm (((𝔅.sep n hn).u ^ 3)⁻¹), mul_assoc]
  exact mul_le_mul_of_nonneg_left (𝔅.xiNorm_comp_succ_le ω h hn ha) (by positivity)

/-- **Inequality (iii)**, second part: `|ã_{j+1}|_ξ ≤ v̂_j^{−3}|ã_j|_ξ`, if the step at the level `n_j` is `U_{n_j}`. -/
lemma xiNorm_comp_add_three_le' {ω : ℕ → Bool} {m₀ n : ℕ} (h : m₀ ≤ n) (hω : ω n = true)
    (hn' : (n + 1) % 3 ≠ 2) (hc : (n + 2) % 3 = 2) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    𝔗.xiNorm (n + 3) (𝔅.comp ω (by omega) a) ≤
      ((𝔅.sep (n + 1) hn').u ^ 3)⁻¹ * 𝔗.xiNorm n (𝔅.comp ω h a) := by
  rw [𝔅.xiNorm_comp_succ_of_conv ω (n := n + 2) (by omega) hc]
  refine (𝔅.xiNorm_comp_succ_le ω (n := n + 1) (by omega) hn' ha).trans ?_
  rw [𝔅.xiNorm_comp_succ_of_true h hω]

/-! ### Inequality (iv): the two flips -/

/-- A composite `comp ω'`, seen from the level `n`, if `ω` and `ω'` agree at all levels `≠ n`. -/
lemma comp_eq_of_agree {ω ω' : ℕ → Bool} {m₀ n M : ℕ} (h : m₀ ≤ n) (hM : n + 1 ≤ M)
    (hag : ∀ l, l ≠ n → ω' l = ω l) (a : 𝔗.K m₀) :
    𝔅.comp ω' (h.trans (Nat.le_of_succ_le hM)) a =
      𝔅.comp ω hM ((if ω' n then 𝔅.U n else 𝔗.V n) (𝔅.comp ω h a)) := by
  rw [← 𝔅.comp_comp ω' (Nat.le_succ_of_le h) hM, 𝔅.comp_succ ω' h,
    𝔅.comp_congr (ω := ω') (ω' := ω) h fun l _ hl => hag l hl.ne,
    𝔅.comp_congr (ω := ω') (ω' := ω) hM fun l hl _ => hag l (by omega)]

variable {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- **Inequality (iv)**, `δ_j ≤ v_j|a_j|_ξ`, for any composite: `g_n(T)` turns `V_n` into `U_n`, with the factor `1/√2`. -/
theorem norm_g_flip_true_le (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) {ω ω' : ℕ → Bool}
    {m₀ n M : ℕ} (h : m₀ ≤ n) (hM : n + 1 ≤ M) (hn : n % 3 = 0) (hn3 : 3 ≤ n) (hsep : n % 3 ≠ 2)
    (hω : ω n = false) (hω' : ω' n = true) (hag : ∀ l, l ≠ n → ω' l = ω l) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    ‖aeval T (𝔅.sep n hsep).g (ι M (𝔅.comp ω (h.trans (Nat.le_of_succ_le hM)) a)) -
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ι M (𝔅.comp ω' (h.trans (Nat.le_of_succ_le hM)) a)‖ ≤
      (𝔅.sep n hsep).u * 𝔗.xiNorm n (𝔅.comp ω h a) := by
  have hsep' : (n + 1) % 3 ≠ 2 := by omega
  have hb := 𝔅.comp_mem_range ω h ha
  rw [𝔅.comp_eq_of_agree h hM (ω' := ω) (fun _ _ => rfl), 𝔅.comp_eq_of_agree h hM hag,
    ite_eq_right (by simp [hω]), ite_eq_left hω', 𝔅.U_sep hsep]
  set b := 𝔅.comp ω h a
  have h1 := 𝔅.norm_g_comp_V_sub_le hι hT ω hn hn3 hM hsep hsep' hb
  have h2 := (𝔅.sep n hsep).norm_g_V_sub (𝔅.two_le_d (by omega)) hb
  have hu' := (𝔅.u_le_of_lt hsep hsep' (Nat.lt_succ_self n)).1
  have hu0' := (𝔅.sep (n + 1) hsep').u_pos
  set L := 𝔅.sep n hsep
  set u' := (𝔅.sep (n + 1) hsep').u
  have hu := L.u_pos
  have hξ := 𝔗.xiNorm_nonneg n b
  have hsplit : aeval T L.g (ι M (𝔅.comp ω hM (𝔗.V n b))) -
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ι M (𝔅.comp ω hM (L.Jm b)) =
      (aeval T L.g (ι M (𝔅.comp ω hM (𝔗.V n b))) -
        ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) L.g (𝔗.V n b)))) +
      ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) L.g (𝔗.V n b) - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • L.Jm b)) := by
    simp only [map_sub, map_smul]; abel
  -- `2v^{−6}v̂² ≤ (1/18)v⁴ ≤ v/2`
  have h3 : 2 * (L.u ^ 6)⁻¹ * u' ^ 2 ≤ L.u / 2 := by
    calc 2 * (L.u ^ 6)⁻¹ * u' ^ 2 ≤ 2 * (L.u ^ 6)⁻¹ * (L.u ^ 5 / 6) ^ 2 := by gcongr
      _ = L.u ^ 4 / 18 := by field_simp; ring
      _ ≤ L.u / 2 := by
        have : L.u ^ 4 ≤ L.u := pow_le_of_le_one hu.le L.u_lt_one.le (by norm_num)
        linarith
  have h4 : L.u / L.lam ≤ L.u / 2 := div_le_div_of_nonneg_left hu.le two_pos L.two_le_lam
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, h2]
  have h5 := mul_le_mul_of_nonneg_right h3 hξ
  have h6 := mul_le_mul_of_nonneg_right h4 hξ
  linarith

/-- **Inequality (iv)**, `δ'_j ≤ (v_j/2)|ã_j|_ξ`, for any composite: `g_n(T)` turns `U_n` into `V_n`, with the factor `√2`. -/
theorem norm_g_flip_false_le (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) {ω ω' : ℕ → Bool}
    {m₀ n M : ℕ} (h : m₀ ≤ n) (hM : n + 1 ≤ M) (hn : n % 3 = 0) (hn3 : 3 ≤ n) (hsep : n % 3 ≠ 2)
    (hω : ω n = true) (hω' : ω' n = false) (hag : ∀ l, l ≠ n → ω' l = ω l) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    ‖aeval T (𝔅.sep n hsep).g (ι M (𝔅.comp ω (h.trans (Nat.le_of_succ_le hM)) a)) -
        ((Real.sqrt 2 : ℝ) : ℂ) • ι M (𝔅.comp ω' (h.trans (Nat.le_of_succ_le hM)) a)‖ ≤
      (𝔅.sep n hsep).u / 2 * 𝔗.xiNorm n (𝔅.comp ω h a) := by
  have hb := 𝔅.comp_mem_range ω h ha
  rw [𝔅.comp_eq_of_agree h hM (ω' := ω) (fun _ _ => rfl), 𝔅.comp_eq_of_agree h hM hag,
    ite_eq_left hω, ite_eq_right (by simp [hω']), 𝔅.U_sep hsep, 𝔅.g_comp_Jm hι hT ω hn hM hsep hb]
  have h2 := (𝔅.sep n hsep).norm_g_Jm_sub (𝔅.two_le_d (by omega)) hb
  rw [← map_smul, ← map_smul, ← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometry.norm_map, h2]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (𝔅.sep n hsep).u_pos.le two_pos (𝔅.sep n hsep).two_le_lam)
    (𝔗.xiNorm_nonneg _ _)

/-! ### Theorem A.1 -/

/-- The levels `l ≡ 0 (mod 3)` with `a ≤ l < b`. -/
def signs (a b l : ℕ) : Bool := decide (a ≤ l ∧ l < b ∧ l % 3 = 0)

lemma signs_eq_true {a b l : ℕ} : signs a b l = true ↔ a ≤ l ∧ l < b ∧ l % 3 = 0 := decide_eq_true_iff

lemma signs_eq_false {a b l : ℕ} : signs a b l = false ↔ ¬(a ≤ l ∧ l < b ∧ l % 3 = 0) :=
  decide_eq_false_iff_not

lemma signs_congr {a b a' b' l : ℕ} (h : (a ≤ l ∧ l < b ∧ l % 3 = 0) ↔ (a' ≤ l ∧ l < b' ∧ l % 3 = 0)) :
    signs a b l = signs a' b' l := decide_eq_decide.2 h

/-- `Π(T) = g_{n_1}(T)⋯g_{n_k}(T)`. The operators commute, but Mathlib's `map_prod` does not see it. -/
private lemma aeval_prod_range (T : L2 →L[ℂ] L2) (p : ℕ → ℂ[X]) (k : ℕ) :
    aeval T (∏ j ∈ Finset.range k, p j) = ((List.range k).map fun j => aeval T (p j)).prod := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, map_mul, ih, List.range_succ]; simp

set_option linter.unusedVariables false in -- the hypotheses are those of the text
/-- **Theorem A.1**, the three displayed statements, with the constants of the text. The paper's levels
`n_1, …, n_k` are `n₁ + 3j`, `0 ≤ j < k`. The hypothesis `k ≥ 1` is not used: for `k = 0`, `w = x_0`. -/
theorem exists_witness (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T)
    {n₀ n₁ k : ℕ} (h0 : n₀ % 3 = 0) (h03 : 3 ≤ n₀) {a₀ : 𝔗.K n₀} (ha₀ : ‖a₀‖ = 1)
    (hran : a₀ ∈ LinearMap.range (𝔗.T n₀).toLinearMap) (hk : 1 ≤ k) (h1 : n₁ % 3 = 0)
    (h01 : n₀ + 3 ≤ n₁) :
    ∃ w : L2, ‖w‖ = (Real.sqrt 2)⁻¹ ^ k ∧
      ‖aeval T (∏ j ∈ Finset.range k, 𝔅.gPoly (n₁ + 3 * j)) (ι n₀ a₀) - w‖ ≤
        5 * 𝔅.uSeq (n₁ - 3) ^ 6 * 𝔗.xiNorm n₀ a₀ ∧
      ‖aeval T (∏ j ∈ Finset.range k, 𝔅.gPoly (n₁ + 3 * j)) w - ι n₀ a₀‖ ≤
        3 * 𝔅.uSeq (n₁ - 3) ^ 6 * 𝔗.xiNorm n₀ a₀ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- the levels
  have s0 : ∀ j, (n₁ + 3 * j) % 3 ≠ 2 := fun j => by omega
  have s1 : ∀ j, (n₁ + 3 * j + 1) % 3 ≠ 2 := fun j => by omega
  have hle : ∀ j, n₀ ≤ n₁ + 3 * j := fun j => by omega
  have hM : n₀ ≤ n₁ + 3 * k := hle k
  -- the vectors `Z(ω)`
  let Z : (ℕ → Bool) → L2 := fun ω => ι (n₁ + 3 * k) (𝔅.comp ω hM a₀)
  have hZ0 : ∀ ω : ℕ → Bool, (∀ l < n₁ + 3 * k, ω l = false) → Z ω = ι n₀ a₀ := fun ω hω => by
    show ι _ (𝔅.comp ω hM a₀) = _
    rw [𝔅.comp_congr (ω' := fun _ => false) hM fun l _ hl => hω l hl, 𝔅.comp_false, hι.iota_Vmn]
  let q : ℕ → L2 := fun j => Z (signs (n₁ + 3 * j) (n₁ + 3 * k))
  let r : ℕ → L2 := fun j => Z (signs n₁ (n₁ + 3 * j))
  have hqk : q k = ι n₀ a₀ := hZ0 _ fun l hl => signs_eq_false.2 (by omega)
  have hr0 : r 0 = ι n₀ a₀ := hZ0 _ fun l hl => signs_eq_false.2 (by omega)
  have hrk : r k = q 0 := rfl
  -- the numbers of the bookkeeping
  let v : ℕ → ℝ := fun j => (𝔅.sep _ (s0 j)).u
  let v' : ℕ → ℝ := fun j => (𝔅.sep _ (s1 j)).u
  let b : ℕ → ℝ := fun j => (𝔅.sep _ (s1 j)).B
  let G : ℕ → L2 →L[ℂ] L2 := fun j => aeval T (𝔅.gPoly (n₁ + 3 * j))
  have hG : ∀ j, G j = aeval T (𝔅.sep _ (s0 j)).g := fun j => by
    show aeval T (𝔅.gPoly _) = _
    rw [𝔅.gPoly_sep (s0 j)]
  let A : ℕ → ℝ := fun j => 𝔗.xiNorm _ (𝔅.comp (fun _ => false) (hle j) a₀)
  let Ω : ℕ → Bool := fun l => decide (n₁ ≤ l ∧ l % 3 = 0)
  let A' : ℕ → ℝ := fun j => 𝔗.xiNorm _ (𝔅.comp Ω (hle j) a₀)
  have hAA' : A' 0 = A 0 := by
    show 𝔗.xiNorm _ _ = 𝔗.xiNorm _ _
    rw [𝔅.comp_congr (ω := Ω) (ω' := fun _ => false) (hle 0) fun l _ hl =>
      decide_eq_false (by omega)]
  -- first recursion
  have hq : ∀ j < k, ‖G j (q (j + 1)) - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • q j‖ ≤ v j * A j := by
    intro j hj
    rw [hG]
    refine (𝔅.norm_g_flip_true_le hι hT (hle j) (by omega) (by omega) (by omega) (s0 j)
      (signs_eq_false.2 (by omega)) (signs_eq_true.2 (by omega))
      (fun l hl => signs_congr (by omega)) hran).trans_eq ?_
    rw [𝔅.comp_congr (ω' := fun _ => false) (hle j) fun l _ hl => signs_eq_false.2 (by omega)]
  -- second recursion
  have hr : ∀ j < k, ‖G j (r (j + 1)) - ((Real.sqrt 2 : ℝ) : ℂ) • r j‖ ≤ v j / 2 * A' j := by
    intro j hj
    rw [hG]
    refine (𝔅.norm_g_flip_false_le hι hT (hle j) (by omega) (by omega) (by omega) (s0 j)
      (signs_eq_true.2 (by omega)) (signs_eq_false.2 (by omega))
      (fun l hl => signs_congr (by omega)) hran).trans_eq ?_
    rw [𝔅.comp_congr (ω := signs n₁ (n₁ + 3 * (j + 1))) (ω' := Ω) (hle j) fun l _ hl =>
      decide_eq_decide.2 (by omega)]
  have hL : ∀ j, ‖G j‖ ≤ 8 * (v j ^ 3)⁻¹ * b j := fun j => by
    rw [hG]; exact 𝔅.norm_aeval_g_le hι hT (by omega) (s0 j) (s1 j)
  have h12 : ∀ j, v' j ≤ v j ^ 5 / 6 ∧ v' j * b j ^ 2 ≤ v j ^ 5 / 21 := fun j =>
    𝔅.u_le_of_lt (s0 j) (s1 j) (Nat.lt_succ_self _)
  have hstep3 : ∀ j, v (j + 1) ≤ v' j ^ 5 / 6 := fun j =>
    (𝔅.u_le_of_lt (s1 j) (s0 (j + 1)) (by omega)).1
  have hsum := bookkeeping (v := v) (v' := v') (b := b) (L := fun j => ‖G j‖) (A := A) (A' := A')
    (δ := fun j => v j * A j) (δ' := fun j => v j / 2 * A' j)
    (fun j => (𝔅.sep _ (s0 j)).u_pos) (fun j => (𝔅.sep _ (s0 j)).u_lt_one.le)
    (fun j => (𝔅.sep _ (s1 j)).u_pos) (fun j => (𝔅.sep _ (s1 j)).one_le_B)
    (fun j => (h12 j).1) (fun j => (h12 j).2) hstep3 (fun j => norm_nonneg _) hL
    (fun j => 𝔗.xiNorm_nonneg _ _) (fun j => 𝔗.xiNorm_nonneg _ _)
    (fun j => 𝔅.xiNorm_comp_add_three_le _ (hle j) (s0 j) (s1 j) (by omega) hran)
    (fun j => 𝔅.xiNorm_comp_add_three_le' (hle j) (decide_eq_true (by omega)) (s1 j) (by omega) hran)
    (fun j => le_rfl) (fun j => le_rfl) k
  -- the factor `v_1|a_1|_ξ`
  have hfac : v 0 * A 0 ≤ 𝔅.uSeq (n₁ - 3) ^ 6 * 𝔗.xiNorm n₀ a₀ := by
    obtain ⟨s, rfl⟩ : ∃ s, n₁ = n₀ + 3 * (s + 1) := ⟨(n₁ - n₀) / 3 - 1, by omega⟩
    have t0 : ∀ j, (n₀ + 3 * j) % 3 ≠ 2 := fun j => by omega
    have t1 : ∀ j, (n₀ + 3 * j + 1) % 3 ≠ 2 := fun j => by omega
    have key := factor_le (v := fun j => (𝔅.sep _ (t0 j)).u) (v' := fun j => (𝔅.sep _ (t1 j)).u)
      (A := fun j => 𝔗.xiNorm _ (𝔅.comp (fun _ => false) (Nat.le_add_right n₀ (3 * j)) a₀))
      (fun j => (𝔅.sep _ (t0 j)).u_pos) (fun j => (𝔅.sep _ (t0 j)).u_lt_one.le)
      (fun j => (𝔅.sep _ (t1 j)).u_pos)
      (fun j => (𝔅.u_le_of_lt (t0 j) (t1 j) (Nat.lt_succ_self _)).1)
      (fun j => (𝔅.u_le_of_lt (t1 j) (t0 (j + 1)) (by omega)).1)
      (fun j => 𝔗.xiNorm_nonneg _ _)
      (fun j => 𝔅.xiNorm_comp_add_three_le _ _ (t0 j) (t1 j) (by omega) hran) s
    have e1 : 𝔗.xiNorm (n₀ + 3 * 0) (𝔅.comp (fun _ => false) (Nat.le_add_right n₀ (3 * 0)) a₀) =
        𝔗.xiNorm n₀ a₀ := congrArg (𝔗.xiNorm n₀) (𝔅.comp_self _ a₀)
    have e2 : 𝔅.uSeq (n₀ + 3 * (s + 1) - 3) = (𝔅.sep _ (t0 s)).u := by
      rw [show n₀ + 3 * (s + 1) - 3 = n₀ + 3 * s by omega, 𝔅.uSeq_sep]
    rw [e2, ← e1]
    exact key
  have hc : ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs2.le]
  have hc0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
  have hprod : aeval T (∏ j ∈ Finset.range k, 𝔅.gPoly (n₁ + 3 * j)) = ((List.range k).map G).prod :=
    aeval_prod_range T _ k
  have R1 := norm_prod_apply_sub_le G (fun j => le_refl ‖G j‖) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) q k hq
  have R2 := norm_prod_apply_sub_le G (fun j => le_refl ‖G j‖) ((Real.sqrt 2 : ℝ) : ℂ) r k hr
  rw [norm_inv, hc, ← hprod, hqk] at R1
  rw [hc, ← hprod, hr0, hrk] at R2
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ k • q 0, ?_, ?_, ?_⟩
  · have : ‖q 0‖ = 1 := by
      show ‖ι _ (𝔅.comp _ hM a₀)‖ = 1
      rw [LinearIsometry.norm_map, LinearIsometry.norm_map, ha₀]
    rw [norm_smul, this, mul_one, norm_pow, norm_inv, hc]
  · linarith [R1.trans hsum.1]
  · set Q := aeval T (∏ j ∈ Finset.range k, 𝔅.gPoly (n₁ + 3 * j))
    have hw : Q (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ k • q 0) - ι n₀ a₀ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ k • (Q (q 0) - ((Real.sqrt 2 : ℝ) : ℂ) ^ k • ι n₀ a₀) := by
      rw [map_smul, smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hc0, one_pow, one_smul]
    rw [hw, norm_smul, norm_pow, norm_inv, hc]
    have h2 := (mul_le_mul_of_nonneg_left R2 (by positivity : 0 ≤ (Real.sqrt 2)⁻¹ ^ k)).trans hsum.2
    rw [hAA'] at h2
    linarith

include 𝔅 in
/-- **Theorem A.1**, last sentence: for every `ε > 0` there are a polynomial `Π` and a vector `w` with
`‖Π(T)x_0‖ < ε`, `‖w‖ < ε` and `‖Π(T)w − x_0‖ < ε`. -/
theorem exists_witness_lt (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) {n₀ : ℕ}
    (h0 : n₀ % 3 = 0) (h03 : 3 ≤ n₀) {a₀ : 𝔗.K n₀} (ha₀ : ‖a₀‖ = 1)
    (hran : a₀ ∈ LinearMap.range (𝔗.T n₀).toLinearMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℂ[X]) (w : L2), ‖aeval T p (ι n₀ a₀)‖ < ε ∧ ‖w‖ < ε ∧ ‖aeval T p w - ι n₀ a₀‖ < ε := by
  -- "choose `k` with `2^{−k/2} < ε/2`"
  have hr0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg 2)
  have hr1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_sqrt_two)
  obtain ⟨k, hk1, hk⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).eventually_lt_const (half_pos hε))).exists
  -- "and then `n_1` with `5u_{n_1−3}⁶|a_0|_ξ < ε/2`"
  have hlim : Tendsto (fun j => 5 * 𝔅.uSeq (3 * j) ^ 6 * 𝔗.xiNorm n₀ a₀) atTop (𝓝 0) := by
    simpa using ((𝔅.tendsto_uSeq.pow 6).const_mul 5).mul_const (𝔗.xiNorm n₀ a₀)
  obtain ⟨j, hjn, hj⟩ := ((eventually_ge_atTop n₀).and (hlim.eventually_lt_const (half_pos hε))).exists
  obtain ⟨w, hw, hw1, hw2⟩ := 𝔅.exists_witness hι hT h0 h03 ha₀ hran hk1 (n₁ := 3 * j + 3) (by omega)
    (by omega)
  rw [Nat.add_sub_cancel] at hw1 hw2
  have hx : 0 ≤ 𝔅.uSeq (3 * j) ^ 6 * 𝔗.xiNorm n₀ a₀ :=
    mul_nonneg (by positivity) (𝔗.xiNorm_nonneg _ _)
  refine ⟨_, w, ?_, by linarith, lt_of_le_of_lt hw2 (by linarith)⟩
  have := norm_le_norm_sub_add (aeval T (∏ i ∈ Finset.range k, 𝔅.gPoly (3 * j + 3 + 3 * i)) (ι n₀ a₀)) w
  linarith

end BCNRData

end InvSubset
