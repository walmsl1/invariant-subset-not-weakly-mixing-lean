/-
InvSubset/Grid/LowPowers.lean — Lemma 4.2 (low powers).

Paper labels: `lem:lowpowers` (Lemma 4.2), `subsec:grids` (Section 4.1), `eq:lowdiff` (4.8),
 `eq:lownorm` (4.9), `eq:lowinter` (4.10), `eq:lowcomp` (4.11).

Paper (`inverse_hyp.tex`), Section 4.1:

  "Lemma 4.2 ([BCNR, Lemma 2.2]). Let 0 < τ ≤ 1 and suppose that ρ^d ≤ 1+τ. Put
   B = max{1+τ, max_{0≤k<d} ‖t^k‖}, and suppose that Σ_∂ ≤ δ, where 2(d+1)B²δ ≤ η ≤ 1. Then
   ‖S − D‖ ≤ η, and for every polynomial p of degree at most d and every copy head J_r K:
     ‖p(S) − p(D)‖ ≤ η|p|₁,                                                        (4.8)
     ‖p(S)‖ ≤ max{‖p(t)‖, (1+τ)|p|₁} + η|p|₁,                                       (4.9)
     max{‖p(S)J_r − J_r p(t)‖, ‖p(S)^* J_r − J_r p(t)^*‖} ≤ η|p|₁,                  (4.10)
     ‖p(S) − Σ_{copy heads} J_r p(t) J_r^*‖ ≤ (1+τ+η)|p|₁,                           (4.11)
   where the sum is over the rows r with a copy head."

Proof route (DEVIATIONS, Grids G7). The paper argues with "the span of each head and each gap reduces
`D`". Here `Q = Σ_{copy heads} J_r J_r^*` (the orthogonal projection onto the copy heads), and one
shows
  `D^k = copyPart(t^k) + D_sh^k (I − Q)`,   hence   `p(D) = copyPart(p(t)) + N_p (I − Q)`,
with `Q N_p (I − Q) = 0` and `‖N_p‖ ≤ Σ_k |p_k| ρ^k ≤ (1+τ)|p|₁` (from `‖D_sh‖ ≤ ρ`). A single
orthogonal-sum lemma, `‖copyPart M + R‖ ≤ max(‖M‖, ‖R‖)` when `QR = RQ = 0`, gives (4.9)–(4.11) and
`‖D^k‖ ≤ B`. The bound `‖S^k − D^k‖ ≤ 2kB²δ` is the paper's induction on
`S^k − D^k = Σ_{j<k} D^{k−1−j}(S − D)S^j`.
-/
import InvSubset.Grid.RowShift

open Polynomial Module
open scoped InnerProductSpace ComplexConjugate InnerProduct

noncomputable section

namespace InvSubset

namespace Grid

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
variable (G : Grid K)

/-! ### Generalities -/

lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (a b : R) (k : ℕ) :
    a ^ k - b ^ k = ∑ j ∈ Finset.range k, b ^ (k - 1 - j) * (a - b) * a ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
    have : ∑ j ∈ Finset.range k, b ^ (k + 1 - 1 - j) * (a - b) * a ^ j = b * (a ^ k - b ^ k) := by
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k + 1 - 1 - j by omega]
    rw [this, pow_succ' a, pow_succ' b, mul_sub, sub_mul]
    abel

lemma l1_eq_sum_range (p : ℂ[X]) :
    l1 p = ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ := by
  unfold l1
  refine Finset.sum_subset (supp_subset_range_natDegree_succ) fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, norm_zero]

lemma l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma l1_X_pow (k : ℕ) : l1 ((X : ℂ[X]) ^ k) = 1 := by
  rw [l1_eq_sum_range, natDegree_X_pow, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [coeff_X_pow, hj]
  · simp

lemma norm_pow_le_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-! ### Coordinates and the shift part `D_sh` -/

lemma sum_phi (x : G.E) : ∑ a : Fin G.rs × Fin G.c, x a • G.phi a.1 a.2 = x := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin G.rs × Fin G.c) ℂ).sum_repr x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, G.phi_fin]

lemma Dsh_apply (x : G.E) : G.Dsh x = ∑ a : Fin G.rs × Fin G.c, x a • G.dimg a := by
  conv_lhs => rw [← G.sum_phi x]
  simp only [map_sum, map_smul, Dsh_phi]

/-- The weight of the shift at the coordinate `a`. -/
def wt (a : Fin G.rs × Fin G.c) : ℂ :=
  if (a.2 : ℕ) < G.n a.1 then
    (if G.isCopy a.1 then 0 else if (a.2 : ℕ) + 1 < G.n a.1 then 1 else 0)
  else (if (a.2 : ℕ) + 1 < G.c then (G.ρ : ℂ) else 0)

lemma dimg_eq (a : Fin G.rs × Fin G.c) : G.dimg a = G.wt a • G.phi a.1 (a.2 + 1) := by
  unfold dimg wt
  split_ifs <;> simp

lemma norm_wt_le (a : Fin G.rs × Fin G.c) : ‖G.wt a‖ ≤ G.ρ := by
  have hρ : 0 ≤ G.ρ := by linarith [G.one_lt_ρ]
  unfold wt
  split_ifs <;> simp [Complex.norm_real, abs_of_nonneg hρ, hρ, G.one_lt_ρ.le]

/-- The weighted truncated shift has norm at most `ρ`. -/
lemma norm_Dsh_le : ‖G.Dsh‖ ≤ G.ρ := by
  have hρ : 0 ≤ G.ρ := by linarith [G.one_lt_ρ]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun x => ?_
  have hsq : ‖G.Dsh x‖ ^ 2 ≤ (G.ρ * ‖x‖) ^ 2 := by
    set v : Fin G.rs × Fin G.c → G.E := fun a => (x a * G.wt a) • G.phi a.1 (a.2 + 1)
    have hD : G.Dsh x = ∑ a, v a := by
      rw [Dsh_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [v, G.dimg_eq, smul_smul]
    have horth : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0 := by
      intro a b hab
      simp only [v, inner_smul_left, inner_smul_right]
      rw [G.inner_phi_phi_of_ne, mul_zero, mul_zero]
      by_contra h
      push Not at h
      apply hab
      exact Prod.ext (Fin.ext h.1) (Fin.ext (by have := h.2; omega))
    have hnorm : ‖∑ a, v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum, Finset.sum_eq_single a (fun b _ hb => horth a b (Ne.symm hb)) (by simp),
        inner_self_eq_norm_sq]
    rw [hD, hnorm, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [v, norm_smul, norm_mul, mul_pow]
    have h1 := G.norm_wt_le a
    have h2 := G.norm_phi_le a.1 (a.2 + 1)
    have h3 : ‖G.wt a‖ ^ 2 ≤ G.ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : ‖G.phi a.1 (a.2 + 1)‖ ^ 2 ≤ 1 := by
      rw [sq]; exact mul_le_one₀ h2 (norm_nonneg _) h2
    calc ‖x a‖ ^ 2 * ‖G.wt a‖ ^ 2 * ‖G.phi a.1 (a.2 + 1)‖ ^ 2
        ≤ ‖x a‖ ^ 2 * G.ρ ^ 2 * 1 := by gcongr
      _ = G.ρ ^ 2 * ‖x a‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### The algebra of `copyPart` -/

/-- `Q = Σ_{copy heads} J_r J_r^*`. -/
def Q : G.E →L[ℂ] G.E := G.copyPart 1

lemma adjJ_dimg {r : ℕ} {U s} (hh : G.head r = .copy U s) (a : Fin G.rs × Fin G.c) :
    (ContinuousLinearMap.adjoint (G.J r U)) (G.dimg a) = 0 := by
  have key : (a.1 : ℕ) ≠ r ∨ G.d ≤ (a.2 : ℕ) + 1 ∨ G.dimg a = 0 := by
    by_cases h : (a.1 : ℕ) = r
    · right
      have hn : G.n a.1 = G.d := by rw [h]; exact G.n_copy hh
      have hc : G.isCopy a.1 = true := by rw [h]; simp [isCopy, hh]
      by_cases h2 : (a.2 : ℕ) < G.d
      · right; simp [dimg, hn, h2, hc]
      · left; omega
    · left; exact h
  rcases key with h | h | h
  · unfold dimg; split_ifs <;> simp [G.adjoint_J_phi (Or.inl h) U]
  · unfold dimg; split_ifs <;> simp [G.adjoint_J_phi (Or.inr h) U]
  · rw [h, map_zero]

lemma adjJ_Dsh {r : ℕ} {U s} (hh : G.head r = .copy U s) (x : G.E) :
    (ContinuousLinearMap.adjoint (G.J r U)) (G.Dsh x) = 0 := by
  rw [Dsh_apply, map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [map_smul, G.adjJ_dimg hh, smul_zero]

lemma copyTerm_mul_Dsh (r : ℕ) (M : K →L[ℂ] K) : G.copyTerm r M * G.Dsh = 0 := by
  ext1 x
  rw [ContinuousLinearMap.mul_apply]
  unfold copyTerm
  split
  · next U s hh => simp [G.adjJ_Dsh hh]
  · simp

lemma Dsh_mul_copyTerm {r : ℕ} (hr : r < G.rs) (M : K →L[ℂ] K) : G.Dsh * G.copyTerm r M = 0 := by
  ext1 x
  rw [ContinuousLinearMap.mul_apply]
  unfold copyTerm
  split
  · next U s hh => simp [G.Dsh_J hr hh]
  · simp

lemma copyPart_mul_Dsh (M : K →L[ℂ] K) : G.copyPart M * G.Dsh = 0 := by
  rw [copyPart, Finset.sum_mul]
  exact Finset.sum_eq_zero fun r _ => G.copyTerm_mul_Dsh r M

lemma Dsh_mul_copyPart (M : K →L[ℂ] K) : G.Dsh * G.copyPart M = 0 := by
  rw [copyPart, Finset.mul_sum]
  exact Finset.sum_eq_zero fun r hr => G.Dsh_mul_copyTerm (Finset.mem_range.mp hr) M

lemma copyTerm_mul_copyTerm {r r' : ℕ} (hr : r < G.rs) (M M' : K →L[ℂ] K) :
    G.copyTerm r M * G.copyTerm r' M' = if r = r' then G.copyTerm r (M * M') else 0 := by
  by_cases h : r = r'
  · subst h
    rw [if_pos rfl]
    unfold copyTerm
    split
    · next U s hh =>
      ext1 x; simp [G.adjoint_J_J hr]
    · simp
  · rw [if_neg h]
    ext1 x
    rw [ContinuousLinearMap.mul_apply]
    rcases hh : G.head r with ⟨U, s⟩ | ⟨m, a, Γ⟩
    · rcases hh' : G.head r' with ⟨U', s'⟩ | ⟨m', a', Γ'⟩
      · simp [copyTerm, hh, hh', G.adjoint_J_J_of_ne (Ne.symm h) U' U]
      · simp [copyTerm, hh, hh']
    · simp [copyTerm, hh]

lemma copyPart_mul (M M' : K →L[ℂ] K) : G.copyPart M * G.copyPart M' = G.copyPart (M * M') := by
  rw [copyPart, copyPart, copyPart, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single r]
  · rw [G.copyTerm_mul_copyTerm (Finset.mem_range.mp hr), if_pos rfl]
  · intro r' _ hne
    rw [G.copyTerm_mul_copyTerm (Finset.mem_range.mp hr), if_neg (Ne.symm hne)]
  · intro h; exact absurd hr h

lemma Q_mul_Q : G.Q * G.Q = G.Q := by rw [Q, copyPart_mul, one_mul]

lemma Q_mul_copyPart (M : K →L[ℂ] K) : G.Q * G.copyPart M = G.copyPart M := by
  rw [Q, copyPart_mul, one_mul]

lemma copyPart_mul_Q (M : K →L[ℂ] K) : G.copyPart M * G.Q = G.copyPart M := by
  rw [Q, copyPart_mul, mul_one]

lemma adjoint_copyTerm (r : ℕ) (M : K →L[ℂ] K) : (ContinuousLinearMap.adjoint (G.copyTerm r M)) = G.copyTerm r (ContinuousLinearMap.adjoint M) := by
  unfold copyTerm
  split
  · simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  · simp

lemma adjoint_copyPart (M : K →L[ℂ] K) : (ContinuousLinearMap.adjoint (G.copyPart M)) = G.copyPart (ContinuousLinearMap.adjoint M) := by
  unfold copyPart
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ => G.adjoint_copyTerm r M

lemma adjoint_Q : (ContinuousLinearMap.adjoint G.Q) = G.Q := by
  rw [Q, adjoint_copyPart, ContinuousLinearMap.adjoint_one]

lemma copyTerm_add (r : ℕ) (M M' : K →L[ℂ] K) :
    G.copyTerm r (M + M') = G.copyTerm r M + G.copyTerm r M' := by
  unfold copyTerm; split <;> simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

lemma copyTerm_smul (r : ℕ) (a : ℂ) (M : K →L[ℂ] K) :
    G.copyTerm r (a • M) = a • G.copyTerm r M := by
  unfold copyTerm
  split
  · rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  · exact (smul_zero (A := G.E →L[ℂ] G.E) a).symm

/-- `copyPart` as a linear map. -/
def copyPartₗ : (K →L[ℂ] K) →ₗ[ℂ] (G.E →L[ℂ] G.E) where
  toFun := G.copyPart
  map_add' M M' := by simp [copyPart, copyTerm_add, Finset.sum_add_distrib]
  map_smul' a M := by simp [copyPart, copyTerm_smul, Finset.smul_sum]

lemma copyPart_aeval (p : ℂ[X]) : G.copyPart (aeval G.t p) =
    ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • G.copyPart (G.t ^ k) := by
  rw [aeval_eq_sum_range]
  exact map_sum G.copyPartₗ _ _ |>.trans (Finset.sum_congr rfl fun k _ => map_smul G.copyPartₗ _ _)

lemma adjJ_copyPart {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (M : K →L[ℂ] K)
    (x : G.E) : (ContinuousLinearMap.adjoint (G.J r U)) (G.copyPart M x) = M ((ContinuousLinearMap.adjoint (G.J r U)) x) := by
  rw [copyPart, ContinuousLinearMap.sum_apply, map_sum, Finset.sum_eq_single r]
  · simp [copyTerm, hh, G.adjoint_J_J hr]
  · intro r' _ hne
    unfold copyTerm
    split
    · next U' s' _ => simp [G.adjoint_J_J_of_ne hne U' U]
    · simp
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

lemma adjJ_Q {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (x : G.E) :
    (ContinuousLinearMap.adjoint (G.J r U)) (G.Q x) = (ContinuousLinearMap.adjoint (G.J r U)) x := by
  rw [Q, G.adjJ_copyPart hr hh]; rfl

/-! ### Norms on the copy heads; `Q` is an orthogonal projection -/

lemma re_inner_Q (x : G.E) : RCLike.re ⟪x, G.Q x⟫_ℂ = ‖G.Q x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right, adjoint_Q,
    ← ContinuousLinearMap.mul_apply, Q_mul_Q]

lemma inner_Q_sub (x : G.E) : ⟪G.Q x, x - G.Q x⟫_ℂ = 0 := by
  rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right, adjoint_Q,
    ← ContinuousLinearMap.adjoint_inner_right G.Q x (G.Q x), adjoint_Q,
    ← ContinuousLinearMap.mul_apply, Q_mul_Q, sub_self]

lemma norm_sq_Q_add (x : G.E) : ‖x‖ ^ 2 = ‖G.Q x‖ ^ 2 + ‖x - G.Q x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (G.inner_Q_sub x)
  rw [add_sub_cancel] at h
  rw [sq, sq, sq, h]

lemma norm_one_sub_Q_le : ‖1 - G.Q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  have h := G.norm_sq_Q_add x
  have h2 : ‖x - G.Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖G.Q x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma re_inner_copyTerm_le {r : ℕ} (M : K →L[ℂ] K) (x : G.E) :
    RCLike.re ⟪x, G.copyTerm r ((ContinuousLinearMap.adjoint M) * M) x⟫_ℂ ≤ ‖M‖ ^ 2 * RCLike.re ⟪x, G.copyTerm r 1 x⟫_ℂ := by
  unfold copyTerm
  split
  · next U s _ =>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.one_apply]
    set y := (ContinuousLinearMap.adjoint (G.J r U)) x
    rw [← ContinuousLinearMap.adjoint_inner_left (G.J r U) _ x,
      ← ContinuousLinearMap.adjoint_inner_left (G.J r U) y x,
      ContinuousLinearMap.adjoint_inner_right M y (M y), inner_self_eq_norm_sq,
      inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm _) 2
  · simp

lemma norm_sq_copyPart_le (M : K →L[ℂ] K) (x : G.E) :
    ‖G.copyPart M x‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖G.Q x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_copyPart, ← ContinuousLinearMap.mul_apply, copyPart_mul, ← re_inner_Q, Q, copyPart,
    copyPart, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, inner_sum, inner_sum,
    map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => G.re_inner_copyTerm_le M x

/-- **Orthogonal sum.** If `Q R = R Q = 0` and `‖R‖ ≤ b`, then `‖copyPart M + R‖ ≤ max(‖M‖, b)`. -/
lemma norm_copyPart_add_le (M : K →L[ℂ] K) (R : G.E →L[ℂ] G.E) {b : ℝ} (hb : 0 ≤ b)
    (hQR : G.Q * R = 0) (hRQ : R * G.Q = 0) (hR : ‖R‖ ≤ b) :
    ‖G.copyPart M + R‖ ≤ max ‖M‖ b := by
  set m := max ‖M‖ b
  have hm : 0 ≤ m := hb.trans (le_max_right _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hm fun x => ?_
  set A := G.copyPart M
  have hAQ : A x = A (G.Q x) := by
    rw [← ContinuousLinearMap.mul_apply, copyPart_mul_Q]
  have hRx : R x = R (x - G.Q x) := by
    rw [map_sub, ← ContinuousLinearMap.mul_apply R G.Q, hRQ, ContinuousLinearMap.zero_apply,
      sub_zero]
  have horth : ⟪A x, R x⟫_ℂ = 0 := by
    rw [show A x = G.Q (A x) by rw [← ContinuousLinearMap.mul_apply, Q_mul_copyPart],
      ← ContinuousLinearMap.adjoint_inner_right, adjoint_Q, ← ContinuousLinearMap.mul_apply, hQR,
      ContinuousLinearMap.zero_apply, inner_zero_right]
  have h1 : ‖A x‖ ^ 2 ≤ m ^ 2 * ‖G.Q x‖ ^ 2 := by
    rw [hAQ]
    refine (G.norm_sq_copyPart_le M _).trans ?_
    rw [← ContinuousLinearMap.mul_apply, Q_mul_Q]
    gcongr
    exact le_max_left _ _
  have h2 : ‖R x‖ ^ 2 ≤ m ^ 2 * ‖x - G.Q x‖ ^ 2 := by
    rw [hRx, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((R.le_opNorm _).trans ?_) 2
    gcongr
    exact hR.trans (le_max_right _ _)
  have hsq : ‖(A + R) x‖ ^ 2 ≤ (m * ‖x‖) ^ 2 := by
    rw [ContinuousLinearMap.add_apply, @norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero,
      mul_pow, G.norm_sq_Q_add x]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-! ### `p(D) = copyPart(p(t)) + N_p (I − Q)` -/

lemma copyPart_mul_Dsh_pow (M : K →L[ℂ] K) (k : ℕ) :
    G.copyPart M * (G.Dsh ^ k * (1 - G.Q)) = 0 := by
  cases k with
  | zero => rw [pow_zero, one_mul, mul_sub, mul_one, copyPart_mul_Q, sub_self]
  | succ k => rw [pow_succ', mul_assoc, ← mul_assoc, copyPart_mul_Dsh, zero_mul]

lemma D_pow_eq (k : ℕ) : G.D ^ k = G.copyPart (G.t ^ k) + G.Dsh ^ k * (1 - G.Q) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    show (1 : G.E →L[ℂ] G.E) = G.Q + (1 - G.Q)
    abel
  | succ k ih =>
    rw [pow_succ', ih, D, add_mul, mul_add, mul_add, copyPart_mul, ← pow_succ',
      G.copyPart_mul_Dsh_pow, Dsh_mul_copyPart, ← mul_assoc, ← pow_succ']
    abel

/-- `N_p = Σ_k p_k D_sh^k`. -/
def Np (p : ℂ[X]) : G.E →L[ℂ] G.E :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • G.Dsh ^ k

lemma aeval_D_eq (p : ℂ[X]) :
    aeval G.D p = G.copyPart (aeval G.t p) + G.Np p * (1 - G.Q) := by
  rw [aeval_eq_sum_range, copyPart_aeval, Np, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D_pow_eq, smul_add, smul_mul_assoc]

lemma Q_mul_Np (p : ℂ[X]) : G.Q * (G.Np p * (1 - G.Q)) = 0 := by
  rw [Np, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm,
    show G.Q * (G.Dsh ^ k * (1 - G.Q)) = 0 from G.copyPart_mul_Dsh_pow 1 k]
  exact smul_zero (A := G.E →L[ℂ] G.E) (p.coeff k)

lemma Np_mul_Q (p : ℂ[X]) : G.Np p * (1 - G.Q) * G.Q = 0 := by
  rw [mul_assoc, sub_mul, one_mul, Q_mul_Q, sub_self, mul_zero]

lemma norm_Np_le {τ : ℝ} (hρd : G.ρ ^ G.d ≤ 1 + τ) {p : ℂ[X]} (hp : p.natDegree ≤ G.d) :
    ‖G.Np p‖ ≤ (1 + τ) * l1 p := by
  have hρ1 := G.one_lt_ρ.le
  rw [Np, l1_eq_sum_range, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : k ≤ G.d := by have := Finset.mem_range.mp hk; omega
  rw [norm_smul, mul_comm]
  gcongr
  calc ‖G.Dsh ^ k‖ ≤ ‖G.Dsh‖ ^ k := norm_pow_le_pow _ _
    _ ≤ G.ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) G.norm_Dsh_le k
    _ ≤ G.ρ ^ G.d := pow_le_pow_right₀ hρ1 hk'
    _ ≤ 1 + τ := hρd

lemma norm_Rp_le {τ : ℝ} (hρd : G.ρ ^ G.d ≤ 1 + τ) {p : ℂ[X]} (hp : p.natDegree ≤ G.d) :
    ‖G.Np p * (1 - G.Q)‖ ≤ (1 + τ) * l1 p :=
  (norm_mul_le _ _).trans (by
    have h1 := G.norm_Np_le hρd hp
    have h2 := G.norm_one_sub_Q_le
    calc ‖G.Np p‖ * ‖1 - G.Q‖ ≤ ‖G.Np p‖ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact h1)

/-- `‖p(D)‖ ≤ max{‖p(t)‖, (1+τ)|p|₁}`. -/
lemma norm_aeval_D_le {τ : ℝ} (hτ : 0 ≤ τ) (hρd : G.ρ ^ G.d ≤ 1 + τ) {p : ℂ[X]}
    (hp : p.natDegree ≤ G.d) : ‖aeval G.D p‖ ≤ max ‖aeval G.t p‖ ((1 + τ) * l1 p) := by
  rw [aeval_D_eq]
  exact G.norm_copyPart_add_le _ _ (mul_nonneg (by linarith) (l1_nonneg p)) (G.Q_mul_Np p)
    (G.Np_mul_Q p) (G.norm_Rp_le hρd hp)

/-- `‖p(D) − Σ_{copy heads} J_r p(t) J_r^*‖ ≤ (1+τ)|p|₁`. -/
lemma norm_aeval_D_sub_copyPart_le {τ : ℝ} (hρd : G.ρ ^ G.d ≤ 1 + τ) {p : ℂ[X]}
    (hp : p.natDegree ≤ G.d) : ‖aeval G.D p - G.copyPart (aeval G.t p)‖ ≤ (1 + τ) * l1 p := by
  rw [aeval_D_eq, add_sub_cancel_left]
  exact G.norm_Rp_le hρd hp

lemma aeval_D_J {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (p : ℂ[X]) :
    aeval G.D p ∘L G.J r U = G.J r U ∘L aeval G.t p := by
  ext1 v
  have hQ : (1 - G.Q) (G.J r U v) = 0 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, Q, G.copyPart_J hr hh,
      ContinuousLinearMap.one_apply, sub_self]
  rw [ContinuousLinearMap.comp_apply, aeval_D_eq, ContinuousLinearMap.add_apply,
    G.copyPart_J hr hh, ContinuousLinearMap.mul_apply, hQ, map_zero, add_zero]
  rfl

lemma adjJ_aeval_D {r : ℕ} (hr : r < G.rs) {U s} (hh : G.head r = .copy U s) (p : ℂ[X]) :
    (ContinuousLinearMap.adjoint (G.J r U)) ∘L aeval G.D p = aeval G.t p ∘L (ContinuousLinearMap.adjoint (G.J r U)) := by
  ext1 x
  have hR : (ContinuousLinearMap.adjoint (G.J r U)) ((G.Np p * (1 - G.Q)) x) = 0 := by
    rw [← G.adjJ_Q hr hh, ← ContinuousLinearMap.mul_apply, Q_mul_Np, ContinuousLinearMap.zero_apply,
      map_zero]
  rw [ContinuousLinearMap.comp_apply, aeval_D_eq, ContinuousLinearMap.add_apply, map_add,
    G.adjJ_copyPart hr hh, hR, add_zero]
  rfl

/-- `‖D^k‖ ≤ B` for `k ≤ d`. -/
lemma norm_D_pow_le {τ B : ℝ} (hτ : 0 ≤ τ) (hρd : G.ρ ^ G.d ≤ 1 + τ) (hB1 : 1 + τ ≤ B)
    (hBt : ∀ k < G.d, ‖G.t ^ k‖ ≤ B) {k : ℕ} (hk : k ≤ G.d) : ‖G.D ^ k‖ ≤ B := by
  have h := G.norm_aeval_D_le hτ hρd (p := X ^ k) (by rw [natDegree_X_pow]; exact hk)
  rw [aeval_X_pow, aeval_X_pow, l1_X_pow, mul_one] at h
  refine h.trans (max_le ?_ hB1)
  rcases Nat.lt_or_ge k G.d with hk' | hk'
  · exact hBt k hk'
  · rw [show k = G.d by omega, G.isBlock.2.2.1, norm_zero]; linarith

/-! ### Lemma 4.2 -/

lemma S_pow_bounds {B δ η : ℝ} (hB1 : 1 ≤ B) (hD : ∀ k ≤ G.d, ‖G.D ^ k‖ ≤ B)
    (hSD : ‖G.S - G.D‖ ≤ δ) (hδη : 2 * (G.d + 1) * B ^ 2 * δ ≤ η) (hη1 : η ≤ 1) :
    ∀ k ≤ G.d, ‖G.S ^ k - G.D ^ k‖ ≤ η ∧ ‖G.S ^ k‖ ≤ 2 * B := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hSD
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hdiff : ‖G.S ^ k - G.D ^ k‖ ≤ η := by
      rw [pow_sub_pow_eq_sum]
      calc ‖∑ j ∈ Finset.range k, G.D ^ (k - 1 - j) * (G.S - G.D) * G.S ^ j‖
          ≤ ∑ j ∈ Finset.range k, B * δ * (2 * B) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have hj := Finset.mem_range.mp hj
            refine (norm_mul_le _ _).trans ?_
            refine mul_le_mul ((norm_mul_le _ _).trans ?_) (ih j hj (by omega)).2
              (norm_nonneg _) (by positivity)
            exact mul_le_mul (hD _ (by omega)) hSD (norm_nonneg _) (by linarith)
        _ = 2 * k * B ^ 2 * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 2 * (G.d + 1) * B ^ 2 * δ := by
            gcongr
            exact_mod_cast (show k ≤ G.d + 1 by omega)
        _ ≤ η := hδη
    refine ⟨hdiff, ?_⟩
    calc ‖G.S ^ k‖ = ‖G.D ^ k + (G.S ^ k - G.D ^ k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖G.D ^ k‖ + ‖G.S ^ k - G.D ^ k‖ := norm_add_le _ _
      _ ≤ B + 1 := add_le_add (hD k hk) (hdiff.trans hη1)
      _ ≤ 2 * B := by linarith

/-- **Lemma 4.2** (BCNR Lemma 2.2). `B` may be any number with `1 + τ ≤ B` and
`‖t^k‖ ≤ B` for `k < d` (the paper takes the least such `B`). The four estimates are (4.8)–(4.11). -/
theorem lowPowers {τ η δ B : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρd : G.ρ ^ G.d ≤ 1 + τ)
    (hB1 : 1 + τ ≤ B) (hBt : ∀ k < G.d, ‖G.t ^ k‖ ≤ B)
    (hbd : G.bd ≤ δ) (hδη : 2 * (G.d + 1) * B ^ 2 * δ ≤ η) (hη1 : η ≤ 1) :
    ‖G.S - G.D‖ ≤ η ∧
    ∀ p : ℂ[X], p.natDegree ≤ G.d →
      ‖aeval G.S p - aeval G.D p‖ ≤ η * l1 p ∧
      ‖aeval G.S p‖ ≤ max ‖aeval G.t p‖ ((1 + τ) * l1 p) + η * l1 p ∧
      (∀ r < G.rs, ∀ U s, G.head r = .copy U s →
        ‖aeval G.S p ∘L G.J r U - G.J r U ∘L aeval G.t p‖ ≤ η * l1 p ∧
        ‖(ContinuousLinearMap.adjoint (aeval G.S p)) ∘L G.J r U - G.J r U ∘L (ContinuousLinearMap.adjoint (aeval G.t p))‖ ≤ η * l1 p) ∧
      ‖aeval G.S p - G.copyPart (aeval G.t p)‖ ≤ (1 + τ + η) * l1 p := by
  have _ := hτ1
  have hSD : ‖G.S - G.D‖ ≤ δ := G.norm_S_sub_D_le.trans hbd
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hSD
  have hB : 1 ≤ B := by linarith
  have hD : ∀ k ≤ G.d, ‖G.D ^ k‖ ≤ B := fun k hk => G.norm_D_pow_le hτ0.le hρd hB1 hBt hk
  have hpow := G.S_pow_bounds hB hD hSD hδη hη1
  have hη0 : 0 ≤ η := le_trans (by positivity) hδη
  -- (4.8)
  have h34 : ∀ p : ℂ[X], p.natDegree ≤ G.d → ‖aeval G.S p - aeval G.D p‖ ≤ η * l1 p := by
    intro p hp
    rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, l1_eq_sum_range,
      Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' : k ≤ G.d := by have := Finset.mem_range.mp hk; omega
    rw [← smul_sub, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpow k hk').1 (norm_nonneg _)
  refine ⟨?_, fun p hp => ⟨h34 p hp, ?_, fun r hr U s hh => ⟨?_, ?_⟩, ?_⟩⟩
  · -- `‖S − D‖ ≤ δ ≤ η`
    refine hSD.trans ?_
    have : 1 ≤ 2 * ((G.d : ℝ) + 1) * B ^ 2 := by
      have : (1 : ℝ) ≤ B ^ 2 := by nlinarith
      have : (0 : ℝ) ≤ G.d := Nat.cast_nonneg _
      nlinarith
    nlinarith
  · -- (4.9)
    calc ‖aeval G.S p‖ = ‖aeval G.D p + (aeval G.S p - aeval G.D p)‖ := by rw [add_sub_cancel]
      _ ≤ ‖aeval G.D p‖ + ‖aeval G.S p - aeval G.D p‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (G.norm_aeval_D_le hτ0.le hρd hp) (h34 p hp)
  · -- (4.10), first estimate
    have : aeval G.S p ∘L G.J r U - G.J r U ∘L aeval G.t p =
        (aeval G.S p - aeval G.D p) ∘L G.J r U := by
      rw [ContinuousLinearMap.sub_comp, G.aeval_D_J hr hh]
    rw [this]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (h34 p hp) (G.opNorm_J_le hr U) (norm_nonneg _)
      (mul_nonneg hη0 (l1_nonneg p))).trans (by rw [mul_one])
  · -- (4.10), second estimate
    have hadj : (ContinuousLinearMap.adjoint (aeval G.D p)) ∘L G.J r U = G.J r U ∘L (ContinuousLinearMap.adjoint (aeval G.t p)) := by
      have h := congrArg ContinuousLinearMap.adjoint (G.adjJ_aeval_D hr hh p)
      simpa [ContinuousLinearMap.adjoint_comp] using h
    have : (ContinuousLinearMap.adjoint (aeval G.S p)) ∘L G.J r U - G.J r U ∘L (ContinuousLinearMap.adjoint (aeval G.t p)) =
        (ContinuousLinearMap.adjoint (aeval G.S p - aeval G.D p)) ∘L G.J r U := by
      rw [map_sub, ContinuousLinearMap.sub_comp, hadj]
    rw [this]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul (h34 p hp) (G.opNorm_J_le hr U) (norm_nonneg _)
      (mul_nonneg hη0 (l1_nonneg p))).trans (by rw [mul_one])
  · -- (4.11)
    calc ‖aeval G.S p - G.copyPart (aeval G.t p)‖
        = ‖(aeval G.S p - aeval G.D p) + (aeval G.D p - G.copyPart (aeval G.t p))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ η * l1 p + (1 + τ) * l1 p :=
          (norm_add_le _ _).trans (add_le_add (h34 p hp) (G.norm_aeval_D_sub_copyPart_le hρd hp))
      _ = (1 + τ + η) * l1 p := by ring

end Grid

end InvSubset
