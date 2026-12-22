/-
InvSubset/IH/Appendix/Transport.lean — composites along the tower, exact transport, and the
bound for `‖g_n(T)‖`.

Paper labels: `lem:bw-coord` (Lemma A.3(d), (e)), `lem:bw-transport` (Lemma A.6), `lem:bw-omega` (Lemma A.7),
`thm:bw-witness` (Theorem A.1), `eq:bw-scales` (A.1), `eq:tw-polylimit` (3.8), `eq:tw-norm` (3.4),
`app:bcnr` (Appendix A).

Paper (`app_bcnr.tex`):

  Lemma A.3: "(d) U_n and V_n map ran T_n into ran T_{n+1}. If supp a ⊆ [0,s), then supp U_na ⊆ [0,s) and, at a
   separation level, supp V_na ⊆ [0,N_n+s). (e) |U_na|_ξ = |a|_ξ for a ∈ K_n, and at a separation level
   |V_na|_ξ ≤ u_n^{−3}|a|_ξ for a ∈ ran T_n."

  Lemma A.6: "(a) Let a ∈ K_m with supp a ⊆ [0,s), and let p be a polynomial with deg p+s ≤ d_m. Then
   p(T_{m+1})U_ma = U_mp(T_m)a and, at a separation level, p(T_{m+1})V_ma = V_mp(T_m)a. (b) Let a ∈ K_{m_0} with
   supp a ⊆ [0,s), let p be a polynomial with deg p+s ≤ d_{m_0}, let m ≥ m_0, and let Φ = Φ_{m−1}⋯Φ_{m_0} : K_{m_0} → K_m with
   Φ_j ∈ {U_j,V_j} for each j (Φ = I if m = m_0). Then p(T)ι_mΦa = ι_mΦp(T_{m_0})a."

  Lemma A.7: "Let n ≡ 0 (mod 3), n ≥ 3, and a ∈ ran T_n. Let M ≥ n+1 and let Φ : K_{n+1} → K_M be a composite as in
   Lemma A.6(b). Then g_n(T)ι_MΦJ_−^{(n)}a = ι_MΦg_n(T_{n+1})J_−^{(n)}a,
   ‖g_n(T)ι_MΦV_na − ι_MΦg_n(T_{n+1})V_na‖ ≤ 2u_n^{−6}u_{n+1}²|a|_ξ."

  Proof of Theorem A.1, inequality (i): "deg g_j = ½d_{n_j+1} and ‖g_j(T_{n_j+1})‖ ≤ (λ_{n_j}^{−1}+v_j^{−3})b_j, so
   (3.4) at the level n_j+1 gives L_j ≤ (λ_{n_j}^{−1}+v_j^{−3})(b_j+3) ≤ 8v_j^{−3}b_j." (Here v_j = u_{n_j},
   b_j = B_{n_j+1}, g_j = g_{n_j}, L_j = ‖g_j(T)‖.)

Lean: the vector `a` is `𝔗.vec m₀ q = q(T_{m₀})e_{m₀}`, and "`supp a ⊆ [0,s)`" is "`deg q < s`".
* `BCNRData.exists_comp_poly`: a composite `comp ω : K_{m₀} → K_m` is the multiplication of `q` by one polynomial `Q`
  with `deg Q + d_{m₀} ≤ d_m`. This is Lemma A.3(d) for supports, over any number of levels.
* Lemma A.6(a), (b) at the finite levels is `BCNRData.aeval_comp_vec`: both sides are the vector with the polynomial
  `Qpq`. `BCNRData.transport` is Lemma A.6(b).
* Lemma A.7 is `g_comp_Jm` and `norm_g_comp_V_sub_le`. The vector `y` of its proof is estimated in `norm_X_pow_gap_le`,
  and `norm_aeval_X_pow_comp_le` is the bound `‖T^Nι_MΦJ_+^{(n)}a‖ ≤ 2^{3/2}u_n^{−3}u_{n+1}²|a|_ξ`, without the factor
  `u_n^{−3}` of `J_+^{(n)}`.
* Inequality (i) is `norm_aeval_g_le`.
-/
import InvSubset.IH.Appendix.Scales

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### Coordinates of `T_n^i`-multiples, and `|·|_ξ` -/

namespace HTower

variable (𝔗 : HTower)

/-- `T_n^{d_n} = 0`, for polynomials. -/
lemma vec_X_pow_mul_eq_zero {n k : ℕ} (hk : 𝔗.d n ≤ k) (q : ℂ[X]) : 𝔗.vec n (X ^ k * q) = 0 := by
  have h : 𝔗.T n ^ k = 0 := pow_eq_zero_of_le hk (𝔗.isBlock n).2.2.1
  rw [← 𝔗.aeval_vec, map_pow, aeval_X, h, zero_apply]

/-- `|p(T_n)e_n|_ξ² = Σ_{i<s} |p_i|²`, if `p(0) = 0` and `deg p < s ≤ d_n`. -/
lemma xiNorm_vec_sq {n s : ℕ} {p : ℂ[X]} (hp : p.natDegree < s) (hs : s ≤ 𝔗.d n)
    (h0 : p.coeff 0 = 0) :
    𝔗.xiNorm n (𝔗.vec n p) ^ 2 = ∑ i ∈ Finset.range s, ‖p.coeff i‖ ^ 2 := by
  rw [𝔗.xiNorm_vec (hp.trans_le hs), Real.sq_sqrt (Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)]
  rw [Finset.sum_subset (Finset.range_subset_range.2 hs) fun i _ hi => by
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (by simpa using hi)), norm_zero]; norm_num]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · subst hi; rw [h0, norm_zero]; norm_num
  · rfl

/-- `|·|_ξ` of `K_n` and of `K_m` agree on polynomials of degree `< min(d_n, d_m)`. -/
lemma xiNorm_vec_eq {n m : ℕ} (h : 𝔗.d n ≤ 𝔗.d m) {p : ℂ[X]} (hp : p.natDegree < 𝔗.d n) :
    𝔗.xiNorm m (𝔗.vec m p) = 𝔗.xiNorm n (𝔗.vec n p) := by
  rw [𝔗.xiNorm_vec (hp.trans_le h), 𝔗.xiNorm_vec hp]
  congr 1
  refine (Finset.sum_subset (Finset.range_subset_range.2 h) fun i _ hi => ?_).symm
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (by simpa using hi)), norm_zero]
  norm_num

end HTower

namespace SepLevel

variable {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n)

/-- **Lemma A.3(e)**: `|J_−^{(n)}a|_ξ = |a|_ξ`. -/
theorem xiNorm_Jm (a : 𝔗.K n) : 𝔗.xiNorm (n + 1) (L.Jm a) = 𝔗.xiNorm n a := by
  obtain ⟨q, hq, rfl⟩ := 𝔗.exists_vec n a
  rw [L.Jm_vec hq, 𝔗.xiNorm_vec_eq (𝔗.H2_mono n) hq]

/-- `V_n` in the cyclic bases, with the scalar inside the polynomial. -/
def vPoly : ℂ[X] := C ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + C ((L.u : ℂ) ^ 3)⁻¹ * X ^ L.N)

lemma V_vec' {q : ℂ[X]} (hq : q.natDegree < 𝔗.d n) :
    𝔗.V n (𝔗.vec n q) = 𝔗.vec (n + 1) (L.vPoly * q) := by
  rw [L.V_vec hq, vPoly, mul_assoc, 𝔗.vec_C_mul]

lemma natDegree_vPoly_le : L.vPoly.natDegree ≤ L.N := by
  rw [vPoly]; compute_degree!

/-- **Lemma A.3(e)**: `|V_na|_ξ ≤ u_n^{−3}|a|_ξ` for `a ∈ ran T_n`. -/
theorem xiNorm_V_le {a : 𝔗.K n} (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    𝔗.xiNorm (n + 1) (𝔗.V n a) ≤ (L.u ^ 3)⁻¹ * 𝔗.xiNorm n a := by
  obtain ⟨q, hq, hq0, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  have hu := L.u_pos
  have hdN := L.d_le_N
  have hu1 : 1 ≤ (L.u ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hu.le L.u_lt_one.le)
  have hcoeff : ∀ i, (L.vPoly * q).coeff i = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (q.coeff i + ((L.u : ℂ) ^ 3)⁻¹ * if L.N ≤ i then q.coeff (i - L.N) else 0) := fun i => by
    rw [vPoly, mul_assoc, coeff_C_mul, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul']
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hu3 : ‖((L.u : ℂ) ^ 3)⁻¹‖ = (L.u ^ 3)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have hdeg : (L.vPoly * q).natDegree < 2 * L.N :=
    natDegree_mul_le.trans_lt (by have := L.natDegree_vPoly_le; omega)
  rw [L.V_vec' hq]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (𝔗.xiNorm_nonneg _ _))
  rw [mul_pow, 𝔗.xiNorm_vec_sq hdeg L.d_succ.ge (by rw [hcoeff]; simp [hq0]),
    𝔗.xiNorm_vec_sq hq le_rfl hq0, two_mul, Finset.sum_range_add]
  have hS : ∑ i ∈ Finset.range L.N, ‖q.coeff i‖ ^ 2 = ∑ i ∈ Finset.range (𝔗.d n), ‖q.coeff i‖ ^ 2 :=
    (Finset.sum_subset (Finset.range_subset_range.2 hdN) fun i _ hi => by
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_le (by simpa using hi)), norm_zero]; norm_num).symm
  have hA : ∑ i ∈ Finset.range L.N, ‖(L.vPoly * q).coeff i‖ ^ 2 =
      1 / 2 * ∑ i ∈ Finset.range (𝔗.d n), ‖q.coeff i‖ ^ 2 := by
    rw [← hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcoeff, ite_eq_right (by simpa using hi), mul_zero, add_zero, norm_mul, mul_pow, h2]
  have hB : ∑ i ∈ Finset.range L.N, ‖(L.vPoly * q).coeff (L.N + i)‖ ^ 2 =
      1 / 2 * (((L.u ^ 3)⁻¹) ^ 2 * ∑ i ∈ Finset.range (𝔗.d n), ‖q.coeff i‖ ^ 2) := by
    rw [← hS, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeff, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < L.N + i by omega), zero_add, norm_mul, norm_mul,
      hu3, mul_pow, h2, mul_pow]
  rw [hA, hB]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (𝔗.d n), ‖q.coeff i‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have := le_mul_of_one_le_left hS0 (one_le_pow₀ hu1 : 1 ≤ ((L.u ^ 3)⁻¹) ^ 2)
  linarith

end SepLevel

/-! ### Composites are multiplications by one polynomial -/

namespace BCNRData

variable {𝔗 : HTower} (𝔅 : BCNRData 𝔗)

include 𝔅 in
/-- **Lemma A.3(e)** at a conversion level, where `V_n = U_n`: `|V_na|_ξ = |a|_ξ`. -/
theorem xiNorm_V_conv {n : ℕ} (hn : n % 3 = 2) (a : 𝔗.K n) :
    𝔗.xiNorm (n + 1) (𝔗.V n a) = 𝔗.xiNorm n a := by
  obtain ⟨q, hq, rfl⟩ := 𝔗.exists_vec n a
  rw [𝔅.V_vec_conv hn hq, 𝔗.xiNorm_vec_eq (𝔗.H2_mono n) hq]

/-- One step: `U_n` and `V_n` are the multiplication by a polynomial `Q` with `deg Q + d_n ≤ d_{n+1}`. -/
lemma exists_step_poly (n : ℕ) (b : Bool) : ∃ Q : ℂ[X], Q.natDegree + 𝔗.d n ≤ 𝔗.d (n + 1) ∧
    ∀ q : ℂ[X], q.natDegree < 𝔗.d n →
      (if b then 𝔅.U n else 𝔗.V n) (𝔗.vec n q) = 𝔗.vec (n + 1) (Q * q) := by
  have h1 : (1 : ℂ[X]).natDegree + 𝔗.d n ≤ 𝔗.d (n + 1) := by
    rw [natDegree_one, zero_add]; exact 𝔗.H2_mono n
  cases b with
  | true => exact ⟨1, h1, fun q hq => by rw [ite_eq_left rfl, 𝔅.U_vec n hq, one_mul]⟩
  | false =>
    by_cases h : n % 3 = 2
    · exact ⟨1, h1, fun q hq => by rw [ite_eq_right (by simp), 𝔅.V_vec_conv h hq, one_mul]⟩
    · refine ⟨(𝔅.sep n h).vPoly, ?_, fun q hq => by rw [ite_eq_right (by simp), (𝔅.sep n h).V_vec' hq]⟩
      have := (𝔅.sep n h).natDegree_vPoly_le
      have := (𝔅.sep n h).d_le_N
      rw [(𝔅.sep n h).d_succ]
      omega

/-- **Lemma A.3(d)** along the tower: a composite `Φ_{m−1}⋯Φ_{m₀}` is the multiplication by one polynomial `Q`, with
`deg Q + d_{m₀} ≤ d_m`. So a vector with support in `[0,s)` goes to one with support in `[0,s+deg Q)`, and
`s + k ≤ d_{m₀}` implies `(s + deg Q) + k ≤ d_m`. -/
lemma exists_comp_poly (ω : ℕ → Bool) {m₀ m : ℕ} (h : m₀ ≤ m) :
    ∃ Q : ℂ[X], Q.natDegree + 𝔗.d m₀ ≤ 𝔗.d m ∧
      ∀ q : ℂ[X], q.natDegree < 𝔗.d m₀ → 𝔅.comp ω h (𝔗.vec m₀ q) = 𝔗.vec m (Q * q) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨1, by rw [natDegree_one, zero_add], fun q _ => by rw [comp_self, one_mul]⟩
  | succ k hk ih =>
    obtain ⟨Q, hQ, hQv⟩ := ih
    obtain ⟨R, hR, hRv⟩ := 𝔅.exists_step_poly k (ω k)
    refine ⟨R * Q, by have := natDegree_mul_le (p := R) (q := Q); omega, fun q hq => ?_⟩
    rw [comp_succ _ _ hk, hQv q hq, hRv _ (natDegree_mul_le.trans_lt (by omega)), mul_assoc]

/-- **Lemma A.3(d)**: composites map `ran T_{m₀}` into `ran T_m`. -/
theorem comp_mem_range (ω : ℕ → Bool) {m₀ m : ℕ} (h : m₀ ≤ m) {a : 𝔗.K m₀}
    (ha : a ∈ LinearMap.range (𝔗.T m₀).toLinearMap) :
    𝔅.comp ω h a ∈ LinearMap.range (𝔗.T m).toLinearMap := by
  obtain ⟨q, hq, hq0, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  obtain ⟨Q, -, hQv⟩ := 𝔅.exists_comp_poly ω h
  rw [hQv q hq]
  exact 𝔗.vec_mem_range (by rw [mul_coeff_zero, hq0, mul_zero])

/-- **Lemma A.6** at the finite levels: `p(T_m)Φa = Φp(T_{m₀})a` if `deg p + s ≤ d_{m₀}`. -/
lemma aeval_comp_vec (ω : ℕ → Bool) {m₀ m : ℕ} (h : m₀ ≤ m) {p q : ℂ[X]}
    (hdeg : p.natDegree + q.natDegree < 𝔗.d m₀) :
    aeval (𝔗.T m) p (𝔅.comp ω h (𝔗.vec m₀ q)) = 𝔅.comp ω h (aeval (𝔗.T m₀) p (𝔗.vec m₀ q)) := by
  obtain ⟨Q, -, hQv⟩ := 𝔅.exists_comp_poly ω h
  rw [hQv q (by omega), 𝔗.aeval_vec, 𝔗.aeval_vec, hQv _ (natDegree_mul_le.trans_lt hdeg), mul_left_comm]

variable {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

/-- **Lemma A.6(b)**: `p(T)ι_mΦa = ι_mΦp(T_{m₀})a` if `supp a ⊆ [0,s)` and `deg p + s ≤ d_{m₀}`. -/
theorem transport (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) (ω : ℕ → Bool)
    {m₀ m : ℕ} (h : m₀ ≤ m) {p q : ℂ[X]} (hdeg : p.natDegree + q.natDegree < 𝔗.d m₀) :
    aeval T p (ι m (𝔅.comp ω h (𝔗.vec m₀ q))) =
      ι m (𝔅.comp ω h (aeval (𝔗.T m₀) p (𝔗.vec m₀ q))) := by
  refine tendsto_nhds_unique (hT.tendsto_aeval hι p _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with M hM
  obtain ⟨Q, hQ, hQv⟩ := 𝔅.exists_comp_poly ω h
  have hdeg' : p.natDegree + (Q * q).natDegree < 𝔗.d m := by
    have := natDegree_mul_le (p := Q) (q := q); omega
  rw [lift_apply, hι.adjoint_iota hM, ← 𝔅.aeval_comp_vec ω h hdeg, hQv q (by omega), ← 𝔅.comp_false hM,
    𝔅.aeval_comp_vec _ hM hdeg', 𝔅.comp_false hM, hι.iota_Vmn hM]

end BCNRData

/-! ### The gap of the next grid -/

namespace SepLevel

variable {𝔗 : HTower} {n : ℕ} (L : SepLevel 𝔗 n)

/-- The estimate of the vector `y` in the proof of Lemma A.7, at one separation level: if `q(0) = 0`, `deg q < s`
and `2s ≤ d_n`, then for all numbers `α`, `β`
`‖(α + βu_n^{−3}z^{N_n})z^{d_n}q‖² ≤ 8(|α|² + |β|²)u_n⁴Σ|q_k|²` in `K_{n+1}`. The indices `d_n + k` lie in the gaps
of the rows `0` and `d_n` (Lemma A.3(c)), and the two rows are orthogonal. -/
lemma norm_X_pow_gap_le {q : ℂ[X]} {s : ℕ} (hq : q.natDegree < s) (hs : 2 * s ≤ 𝔗.d n) (α β : ℂ) :
    ‖𝔗.vec (n + 1) (X ^ 𝔗.d n * ((C α + C (β * ((L.u : ℂ) ^ 3)⁻¹) * X ^ L.N) * q))‖ ^ 2 ≤
      8 * (‖α‖ ^ 2 + ‖β‖ ^ 2) * L.u ^ 4 * ∑ k ∈ Finset.range s, ‖q.coeff k‖ ^ 2 := by
  have hu := L.u_pos
  have hu0 : (L.u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hP := L.lt_P
  have hd := 𝔗.one_le_d n
  have hρ1 := one_lt_rho (𝔗 := 𝔗) (n := n)
  have hρ2 := rho_pow_le (𝔗 := 𝔗) (n := n)
  set ρ := (1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹) with hρ
  -- the rows `0` and `d_n`
  let r : ℕ → ℂ := fun k => q.coeff k * ((L.u ^ 2 * ρ ^ (𝔗.d n + k) : ℝ) : ℂ)
  let x : ℕ → 𝔗.K (n + 1) := fun k => coordVec L.grid.φ 0 (𝔗.d n + k)
  let y : ℕ → 𝔗.K (n + 1) := fun k => coordVec L.grid.φ (𝔗.d n) (𝔗.d n + k)
  have hexp : 𝔗.vec (n + 1) (X ^ 𝔗.d n * ((C α + C (β * ((L.u : ℂ) ^ 3)⁻¹) * X ^ L.N) * q)) =
      ∑ k ∈ Finset.range s, r k • (α • x k + β • y k) := by
    have h1 : X ^ 𝔗.d n * ((C α + C (β * ((L.u : ℂ) ^ 3)⁻¹) * X ^ L.N) * q) =
        ∑ k ∈ Finset.range s, (C (q.coeff k * α) * X ^ (𝔗.d n + k) +
          C (q.coeff k * (β * ((L.u : ℂ) ^ 3)⁻¹)) * X ^ (L.N + (𝔗.d n + k))) := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [C_mul, pow_add]; ring
    rw [h1, HTower.vec, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    rw [← HTower.vec, 𝔗.vec_add, 𝔗.vec_C_mul, 𝔗.vec_C_mul, 𝔗.vec_X_pow, 𝔗.vec_X_pow,
      L.pow_e_gap_zero (by omega) (by omega), L.pow_e_gap_one (by omega) (by omega), smul_add,
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 2
    · simp only [r, hρ]; ring
    · simp only [r, hρ]; push_cast; field_simp
  -- the vectors `αx_k + βy_k` are orthogonal
  have hinner : ∀ k ∈ Finset.range s, ∀ l ∈ Finset.range s,
      ⟪α • x k + β • y k, α • x l + β • y l⟫_ℂ =
        if k = l then ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro k hk l hl
    have hk := Finset.mem_range.1 hk
    have h0 : (0 : ℕ) < 2 * 𝔗.d n := by omega
    have h1 : 𝔗.d n < 2 * 𝔗.d n := by omega
    have h2 : 𝔗.d n + k < L.P := by omega
    have h3 : (0 : ℕ) ≠ 𝔗.d n := by omega
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, x, y,
      inner_coordVec L.grid.φ h0 h2, inner_coordVec L.grid.φ h1 h2, h3, h3.symm, false_and, true_and,
      ite_false, add_right_inj, mul_zero, add_zero, zero_add]
    split_ifs with hkl
    · push_cast
      rw [mul_one, mul_one, ← Complex.conj_mul', ← Complex.conj_mul']; ring
    · simp
  have hnorm : ‖∑ k ∈ Finset.range s, r k • (α • x k + β • y k)‖ ^ 2 =
      ∑ k ∈ Finset.range s, ‖r k‖ ^ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    have h : ((‖∑ k ∈ Finset.range s, r k • (α • x k + β • y k)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k ∈ Finset.range s, ‖r k‖ ^ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := 𝔗.K (n + 1)) _).symm.trans ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => by
        rw [inner_smul_left, inner_smul_right, hinner k hk l hl, ite_eq_right hlk.symm]; simp,
        inner_smul_left, inner_smul_right, hinner k hk k hk, ite_eq_left rfl, ← mul_assoc,
        Complex.conj_mul']
      push_cast; rfl
    exact_mod_cast h
  rw [hexp, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  -- `ρ_n^{2(d_n+k)} ≤ ρ_n^{3d_n} ≤ 8`
  have h8 : (ρ ^ (𝔗.d n + k)) ^ 2 ≤ 8 := by
    calc (ρ ^ (𝔗.d n + k)) ^ 2 = ρ ^ ((𝔗.d n + k) * 2) := (pow_mul _ _ _).symm
      _ ≤ ρ ^ (𝔗.d n * 3) := pow_le_pow_right₀ hρ1.le (by omega)
      _ = (ρ ^ 𝔗.d n) ^ 3 := pow_mul _ _ _
      _ ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hρ2 _
      _ = 8 := by norm_num
  have hr : ‖r k‖ ^ 2 = ‖q.coeff k‖ ^ 2 * (L.u ^ 4 * (ρ ^ (𝔗.d n + k)) ^ 2) := by
    simp only [r]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  rw [hr]
  calc _ = (‖q.coeff k‖ ^ 2 * L.u ^ 4 * (‖α‖ ^ 2 + ‖β‖ ^ 2)) * (ρ ^ (𝔗.d n + k)) ^ 2 := by ring
    _ ≤ (‖q.coeff k‖ ^ 2 * L.u ^ 4 * (‖α‖ ^ 2 + ‖β‖ ^ 2)) * 8 :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

/-- `deg g_n ≤ N_n = ½d_{n+1}` -/
lemma natDegree_g_le : L.g.natDegree ≤ L.N := by
  have hP := L.P_ge
  have h1 : L.P - 1 ≤ L.N := (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (𝔗.one_le_d n))
  rw [g]
  refine natDegree_add_le_of_degree_le ((natDegree_C_mul_X_pow_le _ _).trans h1)
    (natDegree_C_mul_X_pow_le _ _)

/-- `|g_n|₁ ≤ λ_n^{−1} + u_n^{−3}` -/
lemma l1_g_le : l1 L.g ≤ L.lam⁻¹ + (L.u ^ 3)⁻¹ := by
  have hu := L.u_pos
  have hl := L.two_le_lam
  refine (Gadget.l1_add_le _ _).trans_eq ?_
  rw [Gadget.l1_C_mul_X_pow, Gadget.l1_C_mul_X_pow, norm_neg, norm_inv, norm_inv, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (by linarith)]

/-- `g_n(A)x = −λ_n^{−1}A^{P^{(n)}−1}x + u_n^{−3}A^{N_n}x` -/
lemma aeval_g_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x : H) :
    aeval A L.g x = (-(L.lam : ℂ)⁻¹) • aeval A ((X : ℂ[X]) ^ (L.P - 1)) x +
      ((L.u : ℂ) ^ 3)⁻¹ • aeval A ((X : ℂ[X]) ^ L.N) x := by
  rw [g, map_add, map_mul, map_mul, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  rfl

end SepLevel

/-! ### Lemma A.7 and inequality (i) -/

namespace BCNRData

variable {𝔗 : HTower} (𝔅 : BCNRData 𝔗) {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}

set_option linter.unusedVariables false in -- the hypotheses are those of the text
/-- **Lemma A.7**, the first copy: `g_n(T)ι_MΦJ_−^{(n)}a = ι_MΦg_n(T_{n+1})J_−^{(n)}a`. The hypothesis
`n ≡ 0 (mod 3)` of the text is not used. -/
theorem g_comp_Jm (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) (ω : ℕ → Bool)
    {n M : ℕ} (hn : n % 3 = 0) (hM : n + 1 ≤ M) (hsep : n % 3 ≠ 2)
    {a : 𝔗.K n} (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    aeval T (𝔅.sep n hsep).g (ι M (𝔅.comp ω hM ((𝔅.sep n hsep).Jm a))) =
      ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) (𝔅.sep n hsep).g ((𝔅.sep n hsep).Jm a))) := by
  obtain ⟨q, hq, -, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  rw [(𝔅.sep n hsep).Jm_vec hq]
  refine 𝔅.transport hι hT ω hM ?_
  have := (𝔅.sep n hsep).natDegree_g_le
  have := (𝔅.sep n hsep).d_le_N
  rw [(𝔅.sep n hsep).d_succ]
  omega

/-- One step `Φ_n` at a separation level, in the form that `norm_X_pow_gap_le` uses: the multiplication by
`α + βu_n^{−3}z^{N_n}` with `|α|² + |β|² = 1` (`α = 1, β = 0` for `U_n`; `α = β = 1/√2` for `V_n`). -/
lemma exists_step_coeffs {n : ℕ} (h : n % 3 ≠ 2) (b : Bool) : ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
    ∀ q : ℂ[X], q.natDegree < 𝔗.d n → (if b then 𝔅.U n else 𝔗.V n) (𝔗.vec n q) =
      𝔗.vec (n + 1) ((C α + C (β * (((𝔅.sep n h).u : ℂ) ^ 3)⁻¹) * X ^ (𝔅.sep n h).N) * q) := by
  cases b with
  | true => exact ⟨1, 0, by simp, fun q hq => by rw [ite_eq_left rfl, 𝔅.U_vec n hq]; simp⟩
  | false =>
    refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ?_, fun q hq => ?_⟩
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    · rw [ite_eq_right (by simp), (𝔅.sep n h).V_vec' hq, SepLevel.vPoly, mul_add, mul_one, ← mul_assoc,
        ← C_mul]

/-- The estimate in the proof of Lemma A.7: for `J_+^{(n)}a = u_n^{−3}w`, `w = (z^{N_n}q)(T_{n+1})e_{n+1}`,
`‖T^{N_n}ι_MΦw‖² ≤ 8u_{n+1}⁴|a|_ξ²`. The vector `w` is transported exactly from the level `n+2` on, and at the
step from `n+1` to `n+2` it falls into the gaps of the grid. -/
lemma norm_aeval_X_pow_comp_le (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) (ω : ℕ → Bool)
    {n M : ℕ} (hM : n + 1 ≤ M) (hsep : n % 3 ≠ 2) (hsep' : (n + 1) % 3 ≠ 2) {q : ℂ[X]}
    (hq : q.natDegree < 𝔗.d n) (hq0 : q.coeff 0 = 0) :
    ‖aeval T ((X : ℂ[X]) ^ (𝔅.sep n hsep).N)
        (ι M (𝔅.comp ω hM (𝔗.vec (n + 1) (X ^ (𝔅.sep n hsep).N * q))))‖ ^ 2 ≤
      8 * (𝔅.sep (n + 1) hsep').u ^ 4 * 𝔗.xiNorm n (𝔗.vec n q) ^ 2 := by
  -- "if `Φ = I`, use `ι_{n+1} = ι_{n+2}V_{n+1}`"
  wlog hM2 : n + 1 + 1 ≤ M generalizing ω M
  · obtain rfl : M = n + 1 := by omega
    have := this (fun _ => false) (Nat.le_succ (n + 1)) le_rfl
    rwa [𝔅.comp_false, 𝔗.Vmn_one, hι.1, ← 𝔅.comp_self ω (𝔗.vec (n + 1) _)] at this
  set L := 𝔅.sep n hsep
  set L' := 𝔅.sep (n + 1) hsep'
  have hdN := L.d_le_N
  have hd' : 𝔗.d (n + 1) = 2 * L.N := L.d_succ
  have hN' : 2 * 𝔗.d (n + 1) ≤ L'.N := by
    rw [SepLevel.N, mul_comm]
    have h1 := L'.P_ge
    have h2 := 𝔗.one_le_d (n + 1)
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : ((X : ℂ[X]) ^ L.N * q).natDegree < 𝔗.d (n + 1) :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
  obtain ⟨α, β, hαβ, hstep⟩ := 𝔅.exists_step_coeffs hsep' (ω (n + 1))
  have hone : 𝔅.comp ω (Nat.le_succ (n + 1)) (𝔗.vec (n + 1) (X ^ L.N * q)) =
      𝔗.vec (n + 1 + 1) ((C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N) * (X ^ L.N * q)) := by
    rw [𝔅.comp_succ ω le_rfl, comp_self, hstep _ hr]
  have hdeg : ((X : ℂ[X]) ^ L.N).natDegree +
      ((C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N) * (X ^ L.N * q)).natDegree < 𝔗.d (n + 1 + 1) := by
    have h1 : (C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N).natDegree ≤ L'.N := by compute_degree!
    have h2 := natDegree_mul_le (p := C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N) (q := X ^ L.N * q)
    rw [natDegree_X_pow, L'.d_succ]
    omega
  rw [← 𝔅.comp_comp ω (Nat.le_succ (n + 1)) hM2, hone, 𝔅.transport hι hT ω hM2 hdeg,
    LinearIsometry.norm_map, LinearIsometry.norm_map, 𝔗.aeval_vec, 𝔗.xiNorm_vec_sq hq le_rfl hq0,
    show (X : ℂ[X]) ^ L.N * ((C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N) * (X ^ L.N * q)) =
      X ^ 𝔗.d (n + 1) * ((C α + C (β * ((L'.u : ℂ) ^ 3)⁻¹) * X ^ L'.N) * q) by rw [hd']; ring]
  have := L'.norm_X_pow_gap_le hq (by omega) α β
  rwa [hαβ, mul_one] at this

set_option linter.unusedVariables false in -- the hypotheses are those of the text
/-- **Lemma A.7**, the second assertion:
`‖g_n(T)ι_MΦV_na − ι_MΦg_n(T_{n+1})V_na‖ ≤ 2u_n^{−6}u_{n+1}²|a|_ξ`. Of the hypotheses `n ≡ 0 (mod 3)` and `n ≥ 3`
of the text only "`n` and `n+1` are separation levels" is used. -/
theorem norm_g_comp_V_sub_le (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T)
    (ω : ℕ → Bool) {n M : ℕ} (hn : n % 3 = 0) (hn3 : 3 ≤ n) (hM : n + 1 ≤ M) (hsep : n % 3 ≠ 2)
    (hsep' : (n + 1) % 3 ≠ 2) {a : 𝔗.K n} (ha : a ∈ LinearMap.range (𝔗.T n).toLinearMap) :
    ‖aeval T (𝔅.sep n hsep).g (ι M (𝔅.comp ω hM (𝔗.V n a))) -
        ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) (𝔅.sep n hsep).g (𝔗.V n a)))‖ ≤
      2 * ((𝔅.sep n hsep).u ^ 6)⁻¹ * (𝔅.sep (n + 1) hsep').u ^ 2 * 𝔗.xiNorm n a := by
  have hJ := 𝔅.g_comp_Jm hι hT ω hn hM hsep ha
  obtain ⟨q, hq, hq0, rfl⟩ := 𝔗.exists_vec_of_mem_range ha
  have hy := 𝔅.norm_aeval_X_pow_comp_le hι hT ω hM hsep hsep' hq hq0
  set L := 𝔅.sep n hsep
  set L' := 𝔅.sep (n + 1) hsep'
  have hu := L.u_pos
  have hu' := L'.u_pos
  have hξ := 𝔗.xiNorm_nonneg n (𝔗.vec n q)
  have hdN := L.d_le_N
  set w := 𝔗.vec (n + 1) (X ^ L.N * q) with hw
  -- the monomial `z^{P−1}` is transported exactly
  have h1 : aeval T ((X : ℂ[X]) ^ (L.P - 1)) (ι M (𝔅.comp ω hM w)) =
      ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) ((X : ℂ[X]) ^ (L.P - 1)) w)) := by
    refine 𝔅.transport hι hT ω hM ?_
    have h2 := natDegree_mul_le (p := (X : ℂ[X]) ^ L.N) (q := q)
    rw [natDegree_X_pow] at h2
    have hP := L.P_ge
    have h3 : 𝔗.d n + L.P ≤ L.N + 1 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (𝔗.one_le_d n)
      have h4 : e * 1 ≤ e * L.P := Nat.mul_le_mul_left _ (by omega)
      rw [SepLevel.N, he, add_mul]
      omega
    rw [natDegree_X_pow, L.d_succ]
    omega
  -- "`T_{n+1}^NJ_+^{(n)}a = 0`"
  have h2 : aeval (𝔗.T (n + 1)) ((X : ℂ[X]) ^ L.N) w = 0 := by
    rw [hw, 𝔗.aeval_vec, ← mul_assoc, ← pow_add]
    exact 𝔗.vec_X_pow_mul_eq_zero (by rw [L.d_succ]; omega) q
  have key : aeval T L.g (ι M (𝔅.comp ω hM (𝔗.V n (𝔗.vec n q)))) -
      ι M (𝔅.comp ω hM (aeval (𝔗.T (n + 1)) L.g (𝔗.V n (𝔗.vec n q)))) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((L.u : ℂ) ^ 3)⁻¹ * ((L.u : ℂ) ^ 3)⁻¹) •
        aeval T ((X : ℂ[X]) ^ L.N) (ι M (𝔅.comp ω hM w)) := by
    rw [L.V_apply, L.Jp_vec hq, ← hw]
    simp only [map_smul, map_add, hJ, L.aeval_g_apply _ w, L.aeval_g_apply T (ι M (𝔅.comp ω hM w)), h1, h2,
      smul_zero, add_zero]
    module
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hz : ‖aeval T ((X : ℂ[X]) ^ L.N) (ι M (𝔅.comp ω hM w))‖ ≤
      2 * Real.sqrt 2 * L'.u ^ 2 * 𝔗.xiNorm n (𝔗.vec n q) := by
    refine le_of_sq_le_sq (hy.trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, mul_pow, hs]; ring
  rw [key, norm_smul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hs0.le]
  calc _ ≤ (Real.sqrt 2)⁻¹ * (L.u ^ 3)⁻¹ * (L.u ^ 3)⁻¹ *
        (2 * Real.sqrt 2 * L'.u ^ 2 * 𝔗.xiNorm n (𝔗.vec n q)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by field_simp

set_option linter.unusedVariables false in -- the hypotheses are those of the text
/-- **Inequality (i) in the proof of Theorem A.1**: `‖g_n(T)‖ ≤ 8u_n^{−3}B_{n+1}`. -/
theorem norm_aeval_g_le (hι : IsTowerEmbedding 𝔗 ι) (hT : IsLimitOp 𝔗 ι T) {n : ℕ}
    (hn : n % 3 = 0) (hsep : n % 3 ≠ 2) (hsep' : (n + 1) % 3 ≠ 2) :
    ‖aeval T (𝔅.sep n hsep).g‖ ≤ 8 * ((𝔅.sep n hsep).u ^ 3)⁻¹ * (𝔅.sep (n + 1) hsep').B := by
  set L := 𝔅.sep n hsep
  set L' := 𝔅.sep (n + 1) hsep'
  have hu := L.u_pos
  have hB := L'.one_le_B
  have hl := Grid.l1_nonneg L.g
  have hdeg : L.g.natDegree < 𝔗.d (n + 1) := by
    have := L.natDegree_g_le; have := L.one_le_N; rw [L.d_succ]; omega
  -- `|g_n|₁ ≤ λ_n^{−1} + u_n^{−3} ≤ 2u_n^{−3}`
  have h1 : l1 L.g ≤ 2 * (L.u ^ 3)⁻¹ := by
    have h2 : 1 ≤ (L.u ^ 3)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hu.le L.u_lt_one.le)
    have h3 : L.lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [L.two_le_lam])
    linarith [L.l1_g_le]
  have h2 : ‖aeval (𝔗.T (n + 1)) L.g‖ ≤ L'.B * l1 L.g :=
    Gadget.norm_aeval_le_mul_l1 _ L'.norm_pow_le hdeg
  have h3 : (1 + 𝔗.τ (n + 1)) * l1 L.g ≤ L'.B * l1 L.g := mul_le_mul_of_nonneg_right L'.B_ge hl
  have h4 : 𝔗.etaTail (n + 1) * l1 L.g ≤ L'.B * l1 L.g :=
    mul_le_mul_of_nonneg_right ((𝔗.etaTail_le_one _).trans hB) hl
  have h5 : L'.B * l1 L.g ≤ L'.B * (2 * (L.u ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h6 : 0 ≤ L'.B * (L.u ^ 3)⁻¹ := mul_nonneg (by linarith) (by positivity)
  calc _ ≤ _ := hT.norm_aeval_le hι hdeg.le
    _ ≤ L'.B * l1 L.g + L'.B * l1 L.g := add_le_add (max_le h2 h3) h4
    _ ≤ _ := by linarith

end BCNRData

end InvSubset
