/-
InvSubset/IH/Appendix/Skew.lean — the identity in the separation grid with two groups.

Paper labels: `app:bcnr` (Appendix A), `lem:bw-skew` (Lemma A.4), `eq:gadget` (4.13),
`def:multigroup` (Definition 4.3).

Paper (`app_bcnr.tex`), Lemma A.4, for a 2-group grid over a block `(K,t,e)` of dimension `d ≥ 2`, with
`V = (J_− + J_+)/√2` and `g(z) = −λ^{-1}z^{P−1} + u^{-3}z^{dP}`:

  "for a ∈ K put ϑ_−(a) = Σ_{k=1}^{d−1} ξ_k(a)φ_{1,k−1}, ϑ_+(a) = Σ_{k=1}^{d−1} ξ_k(a)φ_{d+1,k−1}; these are
   orthogonal vectors of norm |a|_ξ. Then, for every a ∈ ran t,
     g(S)J_−a = √2 Va − (u/λ)ϑ_−(a),   g(S)J_+a = −J_+a − (u/λ)ϑ_+(a),
     g(S)Va = (1/√2)J_−a − (u/(√2λ))(ϑ_−(a) + ϑ_+(a)).
   Consequently ‖g(S)J_−a − √2 Va‖ = ‖g(S)Va − (1/√2)J_−a‖ = (u/λ)|a|_ξ."

Lean, at a separation level `L : SepLevel 𝔗 n` with `d = d_n ≥ 2`: a vector of `ran T_n` is `a = p(T_n)e_n` with
`deg p < d` and `p(0) = 0`, and `ξ_k(a) = p_k`.
* `SepLevel.rowVec r p` is `Σ_{k<d−1} p_{k+1}φ_{r,k}`; so `ϑ_−(a) = rowVec 1 p` and `ϑ_+(a) = rowVec (d+1) p`.
  `inner_rowVec_self`, `inner_rowVec_of_ne`: they are orthogonal, of norm `|a|_ξ`.
* `g_Jm_vec`, `g_Jp_vec`, `g_V_vec` are the three identities; `norm_g_Jm_sub`, `norm_g_V_sub` are the last line.

The proof is that of the text. For `1 ≤ k < d` the second line of (4.13), with `j = 1` and `i = k−1`, gives
`S^{P−1}h_{0,k} = h_{1,k−1} = −λh_{0,k} + uφ_{1,k−1}` (`vec_shift_zero`), and in the second group
`S^{P−1}h_{d,k} = h_{d+1,k−1} = λh_{d,k} + u⁴φ_{d+1,k−1}` (`vec_shift_one`), with `S^{dP}h_{d,k} = 0` (`vec_shift_last`).
Multiply by `p_k = ξ_k(a)` and add.
-/
import InvSubset.IH.Appendix.Basic

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-- The coordinates `φ_{r,i}` in range are orthonormal. -/
private lemma inner_coordVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {R P : ℕ}
    (φ : OrthonormalBasis (Fin R × Fin P) ℂ E) {r r' i i' : ℕ} (hr : r < R) (hr' : r' < R)
    (hi : i < P) (hi' : i' < P) :
    ⟪coordVec φ r i, coordVec φ r' i'⟫_ℂ = if r = r' ∧ i = i' then 1 else 0 := by
  rw [coordVec, coordVec, dite_eq_left ⟨hr, hi⟩, dite_eq_left ⟨hr', hi'⟩, φ.inner_eq_ite]
  simp only [Prod.mk.injEq, Fin.mk.injEq]

/-- `p(T_n)e_n`, moved by `m` places, for `p(0) = 0`: the sum starts at `k = 1`. -/
private lemma HTower.vec_X_pow_mul_eq_sum (𝔗 : HTower) (n m : ℕ) {N : ℕ} {p : ℂ[X]} (hp : p.natDegree < N)
    (h0 : p.coeff 0 = 0) :
    𝔗.vec n (X ^ m * p) =
      ∑ k ∈ Finset.range (N - 1), p.coeff (k + 1) • (𝔗.T n ^ (m + (k + 1))) (𝔗.e n) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [← 𝔗.aeval_vec, 𝔗.vec_eq_sum hp, Finset.sum_range_succ', h0, zero_smul, add_zero, map_sum,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_pow, aeval_X, pow_add _ m]; rfl

namespace SepLevel

variable {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n)

/-- `Σ_{k<d−1} p_{k+1} φ_{r,k}`. For `a = p(T_n)e_n` this is `ϑ_−(a)` if `r = 1` and `ϑ_+(a)` if `r = d+1`. -/
def rowVec (r : ℕ) (p : ℂ[X]) : 𝔗.K (n + 1) :=
  ∑ k ∈ Finset.range (𝔗.d n - 1), p.coeff (k + 1) • coordVec L.grid.φ r k

lemma inner_rowVec_of_ne {r r' : ℕ} (hr : r < 2 * 𝔗.d n) (hr' : r' < 2 * 𝔗.d n) (h : r ≠ r')
    (p : ℂ[X]) : ⟪L.rowVec r p, L.rowVec r' p⟫_ℂ = 0 := by
  have hP := L.P_ge
  rw [rowVec, rowVec, sum_inner]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hk hl
  rw [inner_smul_left, inner_smul_right, inner_coordVec _ hr hr' (by omega) (by omega),
    ite_eq_right fun h' => h h'.1, mul_zero, mul_zero]

/-- `|p(T_n)e_n|_ξ² = Σ_{k<d−1} |p_{k+1}|²`. -/
private lemma xiNorm_vec_sq {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    𝔗.xiNorm n (𝔗.vec n p) ^ 2 = ∑ k ∈ Finset.range (𝔗.d n - 1), ‖p.coeff (k + 1)‖ ^ 2 := by
  rw [𝔗.xiNorm_vec hp, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)]
  obtain ⟨M, hM⟩ : ∃ M, 𝔗.d n = M + 1 := ⟨𝔗.d n - 1, by omega⟩
  rw [hM, Finset.sum_range_succ', Nat.add_sub_cancel]
  simp

lemma norm_rowVec_sq {r : ℕ} (hr : r < 2 * 𝔗.d n) {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    ‖L.rowVec r p‖ ^ 2 = 𝔗.xiNorm n (𝔗.vec n p) ^ 2 := by
  have hP := L.P_ge
  have h : ⟪L.rowVec r p, L.rowVec r p⟫_ℂ =
      ((∑ k ∈ Finset.range (𝔗.d n - 1), ‖p.coeff (k + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [rowVec, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem k hk]
    · rw [Finset.mem_range] at hk
      rw [inner_smul_left, inner_smul_right, inner_coordVec _ hr hr (by omega) (by omega),
        ite_eq_left ⟨rfl, rfl⟩, mul_one, Complex.conj_mul', Complex.ofReal_pow]
    · intro l hl hlk
      rw [Finset.mem_range] at hk hl
      rw [inner_smul_left, inner_smul_right, inner_coordVec _ hr hr (by omega) (by omega),
        ite_eq_right fun h' => hlk h'.2.symm, mul_zero, mul_zero]
  rw [xiNorm_vec_sq hp]
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)

/-- `‖ϑ_∓(a)‖ = |a|_ξ` -/
lemma norm_rowVec {r : ℕ} (hr : r < 2 * 𝔗.d n) {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    ‖L.rowVec r p‖ = 𝔗.xiNorm n (𝔗.vec n p) :=
  (sq_eq_sq₀ (norm_nonneg _) (𝔗.xiNorm_nonneg _ _)).1 (L.norm_rowVec_sq hr hp)

/-- `‖ϑ_−(a) + ϑ_+(a)‖ = √2 |a|_ξ` -/
lemma norm_rowVec_add {r r' : ℕ} (hr : r < 2 * 𝔗.d n) (hr' : r' < 2 * 𝔗.d n) (h : r ≠ r')
    {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    ‖L.rowVec r p + L.rowVec r' p‖ = Real.sqrt 2 * 𝔗.xiNorm n (𝔗.vec n p) := by
  have h1 := norm_add_pow_two (𝕜 := ℂ) (L.rowVec r p) (L.rowVec r' p)
  rw [L.inner_rowVec_of_ne hr hr' h, L.norm_rowVec_sq hr hp, L.norm_rowVec_sq hr' hp, map_zero,
    mul_zero, add_zero] at h1
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (𝔗.xiNorm_nonneg _ _)), h1,
    mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- `S^{P−1}h_{0,k} = −λh_{0,k} + uφ_{1,k−1}` for `1 ≤ k < d`, multiplied by `p_k` and added. -/
private lemma vec_shift_zero {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (h0 : p.coeff 0 = 0) :
    𝔗.vec (n + 1) (X ^ (L.P - 1) * p) =
      -(L.lam : ℂ) • 𝔗.vec (n + 1) p + (L.u : ℂ) • L.rowVec 1 p := by
  have hP := L.P_ge
  have h1 := 𝔗.vec_X_pow_mul_eq_sum (n + 1) 0 hp h0
  rw [pow_zero, one_mul] at h1
  rw [𝔗.vec_X_pow_mul_eq_sum (n + 1) _ hp h0, h1, rowVec, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h := L.grid.recur 0 1 k le_rfl (by omega)
  simp only [chainVec, Fin.val_zero, zero_mul, zero_add, one_mul, Nat.sub_self,
    Matrix.cons_val_zero, Complex.ofReal_neg] at h
  rw [show L.P - 1 + (k + 1) = L.P + k by omega, h, zero_add, smul_add, smul_comm (p.coeff _),
    smul_comm (p.coeff _)]

/-- `S^{P−1}h_{d,k} = λh_{d,k} + u⁴φ_{d+1,k−1}` for `1 ≤ k < d`, multiplied by `p_k` and added. -/
private lemma vec_shift_one {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (h0 : p.coeff 0 = 0) :
    𝔗.vec (n + 1) (X ^ (L.P - 1) * (X ^ L.N * p)) =
      (L.lam : ℂ) • 𝔗.vec (n + 1) (X ^ L.N * p) + (L.u : ℂ) ^ 4 • L.rowVec (𝔗.d n + 1) p := by
  have hP := L.P_ge
  rw [← mul_assoc, ← pow_add, 𝔗.vec_X_pow_mul_eq_sum (n + 1) _ hp h0,
    𝔗.vec_X_pow_mul_eq_sum (n + 1) _ hp h0, rowVec, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have h := L.grid.recur 1 1 k le_rfl (by omega)
  simp only [chainVec, Fin.val_one, one_mul, Nat.add_sub_cancel, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_pow] at h
  rw [show L.P - 1 + L.N + (k + 1) = (𝔗.d n + 1) * L.P + k by rw [add_one_mul, N]; omega, h, N,
    smul_add, smul_comm (p.coeff _), smul_comm (p.coeff _)]

/-- `S^{dP}h_{d,k} = 0`, multiplied by `p_k` and added: the chain ends after the second group. -/
private lemma vec_shift_last (p : ℂ[X]) : 𝔗.vec (n + 1) (X ^ L.N * (X ^ L.N * p)) = 0 := by
  have h := L.grid.pow_last
  rw [show 2 * 𝔗.d n * L.P = L.N + L.N by rw [N]; ring] at h
  rw [← mul_assoc, ← pow_add, mul_comm, ← 𝔗.aeval_vec, 𝔗.vec_X_pow, h, map_zero]

/-- `g(S)` on a vector of `K_{n+1}`. -/
private lemma g_vec (q : ℂ[X]) :
    aeval (𝔗.T (n + 1)) L.g (𝔗.vec (n + 1) q) =
      -(L.lam : ℂ)⁻¹ • 𝔗.vec (n + 1) (X ^ (L.P - 1) * q) +
        ((L.u : ℂ) ^ 3)⁻¹ • 𝔗.vec (n + 1) (X ^ L.N * q) := by
  rw [𝔗.aeval_vec, g, add_mul, mul_assoc, mul_assoc, 𝔗.vec_add, 𝔗.vec_C_mul, 𝔗.vec_C_mul]

/-- **Lemma A.4, first identity**: `g(S)J_−a = J_−a + J_+a − (u/λ)ϑ_−(a)`, where `J_−a + J_+a = √2 Va`. -/
lemma g_Jm_vec {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (h0 : p.coeff 0 = 0) :
    aeval (𝔗.T (n + 1)) L.g (L.Jm (𝔗.vec n p)) =
      L.Jm (𝔗.vec n p) + L.Jp (𝔗.vec n p) - ((L.u / L.lam : ℝ) : ℂ) • L.rowVec 1 p := by
  have hl : (L.lam : ℂ) ≠ 0 := by
    have := L.two_le_lam
    exact_mod_cast (show L.lam ≠ 0 by linarith)
  rw [L.Jp_vec hp, L.Jm_vec hp, L.g_vec, L.vec_shift_zero hp h0]
  push_cast
  match_scalars <;> field_simp

/-- **Lemma A.4, second identity**: `g(S)J_+a = −J_+a − (u/λ)ϑ_+(a)`. -/
lemma g_Jp_vec {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (h0 : p.coeff 0 = 0) :
    aeval (𝔗.T (n + 1)) L.g (L.Jp (𝔗.vec n p)) =
      -L.Jp (𝔗.vec n p) - ((L.u / L.lam : ℝ) : ℂ) • L.rowVec (𝔗.d n + 1) p := by
  have hl : (L.lam : ℂ) ≠ 0 := by
    have := L.two_le_lam
    exact_mod_cast (show L.lam ≠ 0 by linarith)
  have hu : (L.u : ℂ) ≠ 0 := by exact_mod_cast L.u_pos.ne'
  rw [L.Jp_vec hp, map_smul, L.g_vec, L.vec_shift_one hp h0, L.vec_shift_last]
  push_cast
  match_scalars <;> field_simp

/-- **Lemma A.4, third identity**: `g(S)Va = (J_−a − (u/λ)(ϑ_−(a) + ϑ_+(a)))/√2`. -/
lemma g_V_vec {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) (h0 : p.coeff 0 = 0) :
    aeval (𝔗.T (n + 1)) L.g (𝔗.V n (𝔗.vec n p)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (L.Jm (𝔗.vec n p) -
        ((L.u / L.lam : ℝ) : ℂ) • (L.rowVec 1 p + L.rowVec (𝔗.d n + 1) p)) := by
  rw [L.V_apply, map_smul, map_add, L.g_Jm_vec hp h0, L.g_Jp_vec hp h0]
  congr 1
  module

private lemma sqrt_two_ne_zero' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 zero_lt_two).ne'

private lemma norm_u_div_lam : ‖((L.u / L.lam : ℝ) : ℂ)‖ = L.u / L.lam := by
  have := L.two_le_lam
  rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg L.u_pos.le (by linarith))]

/-- **Lemma A.4, first norm**: `‖g(S)J_−a − √2 Va‖ = (u/λ)|a|_ξ` for `a ∈ ran T_n`. -/
theorem norm_g_Jm_sub (hd : 2 ≤ 𝔗.d n) {a : 𝔗.K n}
    (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    ‖aeval (𝔗.T (n + 1)) L.g (L.Jm a) - ((Real.sqrt 2 : ℝ) : ℂ) • 𝔗.V n a‖ =
      L.u / L.lam * 𝔗.xiNorm n a := by
  obtain ⟨p, hp, h0, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  rw [L.g_Jm_vec hp h0, L.V_apply, smul_inv_smul₀ sqrt_two_ne_zero', sub_sub_cancel_left, norm_neg,
    norm_smul, L.norm_u_div_lam, L.norm_rowVec (by omega) hp]

/-- **Lemma A.4, second norm**: `‖g(S)Va − J_−a/√2‖ = (u/λ)|a|_ξ` for `a ∈ ran T_n`. -/
theorem norm_g_V_sub (hd : 2 ≤ 𝔗.d n) {a : 𝔗.K n}
    (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    ‖aeval (𝔗.T (n + 1)) L.g (𝔗.V n a) - ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • L.Jm a‖ =
      L.u / L.lam * 𝔗.xiNorm n a := by
  obtain ⟨p, hp, h0, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  rw [L.g_V_vec hp h0, ← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg, norm_smul,
    L.norm_u_div_lam, L.norm_rowVec_add (by omega) (by omega) (by omega) hp, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  field_simp

end SepLevel

end InvSubset
