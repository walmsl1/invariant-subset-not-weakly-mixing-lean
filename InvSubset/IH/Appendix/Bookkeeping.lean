/-
InvSubset/IH/Appendix/Bookkeeping.lean — the two recursions and the sums in the proof of Theorem A.1, for
abstract operators and real sequences. Nothing here mentions a tower.

Paper labels: `app:bcnr` (Appendix A), `thm:bw-witness` (Theorem A.1), `eq:bw-v1` (A.3),
`lem:bw-coord` (Lemma A.3), `lem:bw-hier` (Lemma A.5).

Paper (`app_bcnr.tex`), proof of Theorem A.1, with `v_j = u_{n_j}`, `v̂_j = u_{n_j+1}`, `b_j = B_{n_j+1}`,
`g_j = g_{n_j}`, `L_j = ‖g_j(T)‖`:

  "First recursion. Let X_{k+1} = x_0 and X_j = g_j(T)X_{j+1}, so that X_1 = Π(T)x_0. We claim that
   ‖X_j − 2^{−(k−j+1)/2}Ψ_ja_j‖ ≤ σ_j, where σ_{k+1} = 0 and σ_j = 2^{−(k−j)/2}δ_j + L_jσ_{j+1}. […] Unfolding,
   ‖Π(T)x_0 − w‖ ≤ σ_1 = Σ_{j=1}^k 2^{−(k−j)/2} δ_j Π_{i<j} L_i."
  "Second recursion. […] ‖Π(T)w − x_0‖ ≤ 2^{−k/2}σ'_1 = Σ_{j=1}^k 2^{−j/2} δ'_j Π_{i<j} L_i."
  "Summation. […] The numbers v_j|a_j|_ξ Π_{i<j}L_i decrease in j, because by (i)–(iii) v_{j+1}|a_{j+1}|_ξL_j ≤ […] =
   (4/3)v_j^{−6}v̂_j²b_j|a_j|_ξ ≤ v_j⁴|a_j|_ξ ≤ v_j|a_j|_ξ. The same holds with ã_j in place of a_j […]. Since
   Σ_{i≥0}2^{−i/2} < 7/2, we get ‖Π(T)x_0 − w‖ ≤ 5v_1|a_1|_ξ, ‖Π(T)w − x_0‖ ≤ 3v_1|a_1|_ξ."
  "The factor v_1|a_1|_ξ. For m = n_0+3i with i ≥ 0 put z_m = u_m|V_{m,n_0}a_0|_ξ. […] z_{m+3} ≤ […] = u_m⁶z_m. In
   particular z_m ≤ z_{n_0} ≤ |a_0|_ξ for all these m."

Lean. Indices start at `0`: the paper's `j = 1, …, k` is `j = 0, …, k−1`. `v' j` is `v̂_j`, and `A j`, `A' j` are
`|a_j|_ξ`, `|ã_j|_ξ`.
* `norm_prod_apply_sub_le`: both recursions, with `c = 1/√2` and with `c = √2`.
* `bookkeeping`: the summation. `bookkeeping_step` is one step of "decrease in j", for `a_j` and `ã_j`; `mul_prod_le` is
  its consequence.
* `factor_le`: the factor `v_1|a_1|_ξ`. Here `v j`, `v' j` are the values of `u` at the levels `n_0+3j`, `n_0+3j+1`, and
  `A j` is `|V_{n_0+3j,n_0}a_0|_ξ`; the paper's `n_1` is `n_0+3(s+1)`.
-/
import Mathlib

open Finset

noncomputable section

namespace InvSubset

/-! ### The recursions -/

/-- **The two recursions in the proof of Theorem A.1.** If `‖G_j q_{j+1} − c q_j‖ ≤ δ_j` for `j < k`, then
`‖G_0G_1⋯G_{k−1}q_k − c^k q_0‖ ≤ Σ_{j<k} |c|^{k−1−j} δ_j Π_{i<j} L_i`. -/
theorem norm_prod_apply_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (G : ℕ → H →L[ℂ] H) {L δ : ℕ → ℝ} (hL : ∀ j, ‖G j‖ ≤ L j) (c : ℂ)
    (q : ℕ → H) (k : ℕ) (h : ∀ j < k, ‖G j (q (j + 1)) - c • q j‖ ≤ δ j) :
    ‖((List.range k).map G).prod (q k) - c ^ k • q 0‖ ≤
      ∑ j ∈ Finset.range k, ‖c‖ ^ (k - 1 - j) * δ j * ∏ i ∈ Finset.range j, L i := by
  induction k generalizing G L δ q with
  | zero => simp
  | succ k ih =>
    have IH := ih (fun j => G (j + 1)) (fun j => hL (j + 1)) (fun j => q (j + 1))
      (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    set Q : H →L[ℂ] H := ((List.range k).map fun j => G (j + 1)).prod with hQ
    have hprod : ((List.range (k + 1)).map G).prod = G 0 * Q := by
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]; rfl
    have hsplit : ((List.range (k + 1)).map G).prod (q (k + 1)) - c ^ (k + 1) • q 0 =
        G 0 (Q (q (k + 1)) - c ^ k • q 1) + c ^ k • (G 0 (q 1) - c • q 0) := by
      rw [hprod, mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul, ← pow_succ]
      abel
    have hL0 : 0 ≤ L 0 := (norm_nonneg _).trans (hL 0)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.sum_range_succ']
    refine add_le_add ?_ ?_
    · refine (((G 0).le_opNorm _).trans
        (mul_le_mul (hL 0) IH (norm_nonneg _) hL0)).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.prod_range_succ', show k + 1 - 1 - (j + 1) = k - 1 - j by omega]
      ring
    · rw [norm_smul, norm_pow, Finset.prod_range_zero, mul_one, Nat.sub_zero, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_left (h 0 k.succ_pos) (by positivity)

/-! ### The summation -/

/-- One step of the summation: `v_{j+1}|a_{j+1}|_ξL_j ≤ v_j|a_j|_ξ`. This is the display in "Summation". -/
private lemma bookkeeping_step {v v' b L A v₁ A₁ : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) (hv'0 : 0 < v')
    (hb : 1 ≤ b) (h1 : v' ≤ v ^ 5 / 6) (h2 : v' * b ^ 2 ≤ v ^ 5 / 21) (h3 : v₁ ≤ v' ^ 5 / 6)
    (hL0 : 0 ≤ L) (hL : L ≤ 8 * (v ^ 3)⁻¹ * b) (hA0 : 0 ≤ A) (hA₁ : 0 ≤ A₁)
    (hA : A₁ ≤ (v ^ 3)⁻¹ * (v' ^ 3)⁻¹ * A) : v₁ * A₁ * L ≤ v * A := by
  have hb0 : 0 < b := by linarith
  -- (ii): `v̂²b ≤ v̂(v̂b²) ≤ v¹⁰/126`
  have hii : v' ^ 2 * b ≤ v ^ 10 / 126 := by
    calc v' ^ 2 * b ≤ v' * (v' * b ^ 2) := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg v') hb0.le) (sub_nonneg.2 hb)]
      _ ≤ v ^ 5 / 6 * (v ^ 5 / 21) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = v ^ 10 / 126 := by ring
  have hv4 : v ^ 4 ≤ v := by
    calc v ^ 4 = v ^ 3 * v := by ring
      _ ≤ 1 * v := mul_le_mul_of_nonneg_right (pow_le_one₀ hv0.le hv1) hv0.le
      _ = v := one_mul v
  calc v₁ * A₁ * L ≤ v' ^ 5 / 6 * ((v ^ 3)⁻¹ * (v' ^ 3)⁻¹ * A) * (8 * (v ^ 3)⁻¹ * b) := by
        refine mul_le_mul (mul_le_mul h3 hA hA₁ (by positivity)) hL hL0 (by positivity)
    _ = 4 / 3 * (v' ^ 2 * b) * (v ^ 6)⁻¹ * A := by field_simp; ring
    _ ≤ 4 / 3 * (v ^ 10 / 126) * (v ^ 6)⁻¹ * A := by gcongr
    _ = 4 / 378 * v ^ 4 * A := by field_simp; ring
    _ ≤ v * A := by
        refine mul_le_mul_of_nonneg_right ?_ hA0
        have : 0 ≤ v ^ 4 := by positivity
        linarith

/-- `v_j|a_j|_ξ Π_{i<j}L_i` is at most its value for `j = 0`. -/
private lemma mul_prod_le {v L A : ℕ → ℝ} (hL0 : ∀ j, 0 ≤ L j)
    (h : ∀ j, v (j + 1) * A (j + 1) * L j ≤ v j * A j) (j : ℕ) :
    v j * A j * ∏ i ∈ Finset.range j, L i ≤ v 0 * A 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ ih
    calc v (j + 1) * A (j + 1) * ∏ i ∈ Finset.range (j + 1), L i
        = v (j + 1) * A (j + 1) * L j * ∏ i ∈ Finset.range j, L i := by
          rw [Finset.prod_range_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h j) (Finset.prod_nonneg fun i _ => hL0 i)

/-- `Σ_{j<k} 2^{−j/2} ≤ 7/2` -/
private lemma sum_inv_sqrt_two_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ j ≤ 7 / 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hr0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.2 h2.le
  have hr : (Real.sqrt 2)⁻¹ ≤ 5 / 7 := by
    rw [inv_le_comm₀ h2 (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h := mul_neg_geom_sum (Real.sqrt 2)⁻¹ k
  have hk : 0 ≤ (Real.sqrt 2)⁻¹ ^ k := pow_nonneg hr0 k
  have hs : 0 ≤ ∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hr0 j
  nlinarith

/-- **The summation in the proof of Theorem A.1**, with the constants `5` and `3` of (A.3). -/
theorem bookkeeping {v v' b L A A' δ δ' : ℕ → ℝ}
    (hv0 : ∀ j, 0 < v j) (hv1 : ∀ j, v j ≤ 1) (hv'0 : ∀ j, 0 < v' j)
    (hb : ∀ j, 1 ≤ b j) (h1 : ∀ j, v' j ≤ v j ^ 5 / 6) (h2 : ∀ j, v' j * b j ^ 2 ≤ v j ^ 5 / 21)
    (h3 : ∀ j, v (j + 1) ≤ v' j ^ 5 / 6) (hL0 : ∀ j, 0 ≤ L j)
    (hL : ∀ j, L j ≤ 8 * (v j ^ 3)⁻¹ * b j) (hA0 : ∀ j, 0 ≤ A j) (hA'0 : ∀ j, 0 ≤ A' j)
    (hA : ∀ j, A (j + 1) ≤ (v j ^ 3)⁻¹ * (v' j ^ 3)⁻¹ * A j)
    (hA' : ∀ j, A' (j + 1) ≤ (v' j ^ 3)⁻¹ * A' j)
    (hδ : ∀ j, δ j ≤ v j * A j) (hδ' : ∀ j, δ' j ≤ v j / 2 * A' j) (k : ℕ) :
    (∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ (k - 1 - j) * δ j * ∏ i ∈ Finset.range j, L i) ≤
        5 * v 0 * A 0 ∧
      (Real.sqrt 2)⁻¹ ^ k *
          (∑ j ∈ Finset.range k, Real.sqrt 2 ^ (k - 1 - j) * δ' j * ∏ i ∈ Finset.range j, L i) ≤
        3 * v 0 * A' 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hr0 : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.2 hs2.le
  have hr1 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  have hP : ∀ j, 0 ≤ ∏ i ∈ Finset.range j, L i := fun j => Finset.prod_nonneg fun i _ => hL0 i
  have hR := mul_prod_le hL0 fun j => bookkeeping_step (hv0 j) (hv1 j) (hv'0 j) (hb j) (h1 j) (h2 j)
    (h3 j) (hL0 j) (hL j) (hA0 j) (hA0 (j + 1)) (hA j)
  have hR' := mul_prod_le hL0 fun j => bookkeeping_step (hv0 j) (hv1 j) (hv'0 j) (hb j) (h1 j)
    (h2 j) (h3 j) (hL0 j) (hL j) (hA'0 j) (hA'0 (j + 1)) <| (hA' j).trans <| by
      refine mul_le_mul_of_nonneg_right ?_ (hA'0 j)
      exact le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg (hv'0 j).le 3))
        ((one_le_inv₀ (pow_pos (hv0 j) 3)).2 (pow_le_one₀ (hv0 j).le (hv1 j)))
  have hS := sum_inv_sqrt_two_pow_le k
  have hC : 0 ≤ v 0 * A 0 := mul_nonneg (hv0 0).le (hA0 0)
  have hC' : 0 ≤ v 0 * A' 0 := mul_nonneg (hv0 0).le (hA'0 0)
  constructor
  · calc _ ≤ ∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ (k - 1 - j) * (v 0 * A 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (hδ j) (hP j)).trans (hR j)) (pow_nonneg hr0 _)
      _ = (∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ j) * (v 0 * A 0) := by
          rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => (Real.sqrt 2)⁻¹ ^ j) k]
      _ ≤ 7 / 2 * (v 0 * A 0) := mul_le_mul_of_nonneg_right hS hC
      _ ≤ 5 * v 0 * A 0 := by linarith
  · calc _ ≤ ∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ j * (v 0 * A' 0 / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hpow : (Real.sqrt 2)⁻¹ ^ k * Real.sqrt 2 ^ (k - 1 - j) = (Real.sqrt 2)⁻¹ ^ (j + 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + (j + 1) := ⟨k - (j + 1), by omega⟩
            rw [show m + (j + 1) - 1 - j = m by omega, pow_add, mul_right_comm, ← mul_pow,
              inv_mul_cancel₀ hs2.ne', one_pow, one_mul]
          have hδL : δ' j * ∏ i ∈ Finset.range j, L i ≤ v 0 * A' 0 / 2 := by
            have := mul_le_mul_of_nonneg_right (hδ' j) (hP j)
            linarith [hR' j]
          calc _ = (Real.sqrt 2)⁻¹ ^ (j + 1) * (δ' j * ∏ i ∈ Finset.range j, L i) := by
                rw [← hpow]; ring
            _ ≤ (Real.sqrt 2)⁻¹ ^ (j + 1) * (v 0 * A' 0 / 2) :=
                mul_le_mul_of_nonneg_left hδL (pow_nonneg hr0 _)
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hr0 hr1 j.le_succ) (by linarith)
      _ = (∑ j ∈ Finset.range k, (Real.sqrt 2)⁻¹ ^ j) * (v 0 * A' 0 / 2) := by
          rw [Finset.sum_mul]
      _ ≤ 7 / 2 * (v 0 * A' 0 / 2) := mul_le_mul_of_nonneg_right hS (by linarith)
      _ ≤ 3 * v 0 * A' 0 := by linarith

/-! ### The factor `v_1|a_1|_ξ` -/

/-- **The factor `v_1|a_1|_ξ` in the proof of Theorem A.1**: with `z_s = v_sA_s`, `z_{s+1} ≤ v_s⁶z_s` and
`z_s ≤ z_0 ≤ A_0`. -/
theorem factor_le {v v' A : ℕ → ℝ} (hv0 : ∀ j, 0 < v j) (hv1 : ∀ j, v j ≤ 1)
    (hv'0 : ∀ j, 0 < v' j)
    (h1 : ∀ j, v' j ≤ v j ^ 5 / 6) (h3 : ∀ j, v (j + 1) ≤ v' j ^ 5 / 6) (hA0 : ∀ j, 0 ≤ A j)
    (hA : ∀ j, A (j + 1) ≤ (v j ^ 3)⁻¹ * (v' j ^ 3)⁻¹ * A j) (s : ℕ) :
    v (s + 1) * A (s + 1) ≤ v s ^ 6 * A 0 := by
  have step : ∀ j, v (j + 1) * A (j + 1) ≤ v j ^ 6 * (v j * A j) := fun j => by
    have hv := hv0 j
    have hv' := hv'0 j
    have hA := hA j
    have hAj := hA0 j
    calc v (j + 1) * A (j + 1) ≤ v' j ^ 5 / 6 * ((v j ^ 3)⁻¹ * (v' j ^ 3)⁻¹ * A j) :=
          mul_le_mul (h3 j) hA (hA0 _) (by positivity)
      _ = v' j ^ 2 / 6 * (v j ^ 3)⁻¹ * A j := by field_simp
      _ ≤ (v j ^ 5 / 6) ^ 2 / 6 * (v j ^ 3)⁻¹ * A j := by gcongr; exact h1 j
      _ = v j ^ 6 * (v j * A j) / 216 := by field_simp; ring
      _ ≤ v j ^ 6 * (v j * A j) := div_le_self (by positivity) (by norm_num)
  have ht : ∀ j, v j * A j ≤ A 0 := fun j => by
    induction j with
    | zero => exact mul_le_of_le_one_left (hA0 0) (hv1 0)
    | succ j ih =>
      exact ((step j).trans (mul_le_of_le_one_left (mul_nonneg (hv0 j).le (hA0 j))
        (pow_le_one₀ (hv0 j).le (hv1 j)))).trans ih
  exact (step s).trans (mul_le_mul_of_nonneg_left (ht s) (pow_nonneg (hv0 s).le 6))

end InvSubset
