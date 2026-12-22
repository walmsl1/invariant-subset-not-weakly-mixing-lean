/-
InvSubset/Gadget/Poly.lean — helpers: the coefficient norm `|p|₁` and truncation modulo `z^N`, as used
in the proofs of Proposition 4.6 (d), (e).

Paper labels: `prop:gadget` (Proposition 4.6), "Hankel forms on blocks" (Section 2.1).

Paper (`inverse_hyp.tex`), Section 2.1: "For a polynomial p(z) = Σ_j p_j z^j we write |p|₁ = Σ_j |p_j|; thus
|pp'|₁ ≤ |p|₁ |p'|₁ for polynomials p, p'." Proof of Proposition 4.6(d): "Let g be the residue of g_0
modulo z^{3dP}, divided by max{1, ‖g_0(S)‖}. Then […] since S^{3dP} = 0, g(S) = g_0(S)/max{1, ‖g_0(S)‖}";
proof of (e): "Its residue modulo z^{3dP} has the same value at S".

Lean: `ptrunc N p = Σ_{k<N} p_k z^k` is the residue of `p` modulo `z^N`.
-/
import InvSubset.Grid.LowPowers

open Polynomial

noncomputable section

namespace InvSubset

namespace Gadget

/-! ### The coefficient norm -/

lemma l1_eq_sum_range_of_lt (p : ℂ[X]) {N : ℕ} (hN : p.natDegree < N) :
    l1 p = ∑ k ∈ Finset.range N, ‖p.coeff k‖ := by
  rw [Grid.l1_eq_sum_range]
  obtain ⟨m, rfl⟩ : ∃ m, N = p.natDegree + 1 + m := ⟨N - (p.natDegree + 1), by omega⟩
  conv_rhs => rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range m, ‖p.coeff (p.natDegree + 1 + x)‖ = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
  rw [this, add_zero]

lemma l1_zero : l1 (0 : ℂ[X]) = 0 := by simp [l1]

lemma l1_add_le (p q : ℂ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  set N := max p.natDegree q.natDegree + 1
  have hp : p.natDegree < N := by omega
  have hq : q.natDegree < N := by omega
  have hpq : (p + q).natDegree < N := (natDegree_add_le p q).trans_lt (by omega)
  rw [l1_eq_sum_range_of_lt _ hpq, l1_eq_sum_range_of_lt _ hp, l1_eq_sum_range_of_lt _ hq,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [coeff_add]; exact norm_add_le _ _

lemma l1_C_mul (a : ℂ) (p : ℂ[X]) : l1 (C a * p) = ‖a‖ * l1 p := by
  have hp : p.natDegree < p.natDegree + 1 := by omega
  have hap : (C a * p).natDegree < p.natDegree + 1 := (natDegree_C_mul_le a p).trans_lt hp
  rw [l1_eq_sum_range_of_lt _ hap, l1_eq_sum_range_of_lt _ hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, norm_mul]

lemma l1_neg (p : ℂ[X]) : l1 (-p) = l1 p := by
  rw [show -p = C (-1) * p by simp, l1_C_mul]; simp

lemma l1_sub_le (p q : ℂ[X]) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg]; exact (l1_add_le _ _).trans (by rw [l1_neg])

lemma l1_C_mul_X_pow (a : ℂ) (n : ℕ) : l1 (C a * X ^ n) = ‖a‖ := by
  rw [l1_C_mul, Grid.l1_X_pow, mul_one]

lemma l1_X_pow_mul (n : ℕ) (q : ℂ[X]) : l1 (X ^ n * q) = l1 q := by
  have hq : q.natDegree < q.natDegree + 1 := by omega
  have hXq : (X ^ n * q).natDegree < n + (q.natDegree + 1) :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  rw [l1_eq_sum_range_of_lt _ hXq, l1_eq_sum_range_of_lt _ hq, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range n, ‖(X ^ n * q).coeff k‖ = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [coeff_X_pow_mul', if_neg (by have := Finset.mem_range.1 hk; omega), norm_zero]
  rw [h1, zero_add]
  exact Finset.sum_congr rfl fun k _ => by
    rw [coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]

lemma l1_mul_le (p q : ℂ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, Finset.sum_mul]
  calc l1 (∑ i ∈ p.support, C (p.coeff i) * X ^ i * q)
      ≤ ∑ i ∈ p.support, l1 (C (p.coeff i) * X ^ i * q) := by
        induction p.support using Finset.induction_on with
        | empty => simp [l1_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (l1_add_le _ _).trans (add_le_add le_rfl ih)
    _ = ∑ i ∈ p.support, ‖p.coeff i‖ * l1 q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, l1_C_mul, l1_X_pow_mul]
    _ = l1 p * l1 q := by rw [← Finset.sum_mul]; rfl

/-- `‖p(t)‖ ≤ B |p|₁` if `deg p < d` and `‖t^k‖ ≤ B` for `k < d`. -/
lemma norm_aeval_le_mul_l1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : E →L[ℂ] E) {d : ℕ} {B : ℝ} (hBt : ∀ k < d, ‖t ^ k‖ ≤ B) {p : ℂ[X]} (hp : p.natDegree < d) :
    ‖aeval t p‖ ≤ B * l1 p := by
  rw [aeval_eq_sum_range, Grid.l1_eq_sum_range, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hBt k (by have := Finset.mem_range.1 hk; omega)) (norm_nonneg _)

/-- `‖t^2‖ ≤ B` for a block of dimension `d` with `‖t^k‖ ≤ B` (`k < d`): if `d ≤ 2` then `t² = 0`. -/
lemma norm_sq_le_of_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t : E →L[ℂ] E} {d : ℕ} {B : ℝ} (htd : t ^ d = 0) (hB : 0 ≤ B) (hBt : ∀ k < d, ‖t ^ k‖ ≤ B) :
    ‖t ^ 2‖ ≤ B := by
  by_cases h : 2 < d
  · exact hBt 2 h
  · rw [show t ^ 2 = t ^ d * t ^ (2 - d) by rw [← pow_add]; congr 1; omega, htd, zero_mul,
      norm_zero]
    exact hB

/-- `‖t‖ ≤ B` similarly. -/
lemma norm_le_of_block {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {t : E →L[ℂ] E} {d : ℕ} {B : ℝ} (hd : 1 ≤ d) (htd : t ^ d = 0) (hB : 0 ≤ B)
    (hBt : ∀ k < d, ‖t ^ k‖ ≤ B) : ‖t‖ ≤ B := by
  by_cases h : 1 < d
  · simpa using hBt 1 h
  · have : d = 1 := by omega
    subst this
    rw [show t = t ^ 1 by rw [pow_one], htd, norm_zero]; exact hB

/-! ### Truncation modulo `z^N` -/

/-- The residue of `p` modulo `z^N`: `Σ_{k<N} p_k z^k`. -/
def ptrunc (N : ℕ) (p : ℂ[X]) : ℂ[X] := ∑ k ∈ Finset.range N, C (p.coeff k) * X ^ k

lemma coeff_ptrunc (N : ℕ) (p : ℂ[X]) (k : ℕ) :
    (ptrunc N p).coeff k = if k < N then p.coeff k else 0 := by
  rw [ptrunc, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma natDegree_ptrunc_lt {N : ℕ} (hN : 0 < N) (p : ℂ[X]) : (ptrunc N p).natDegree < N := by
  have : (ptrunc N p).natDegree ≤ N - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_ptrunc, if_neg (by omega)]
  omega

lemma X_pow_dvd_ptrunc {n N : ℕ} {p : ℂ[X]} (h : X ^ n ∣ p) : X ^ n ∣ ptrunc N p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [coeff_ptrunc]
  split_ifs <;> simp [h k hk]

lemma l1_ptrunc_le (N : ℕ) (p : ℂ[X]) : l1 (ptrunc N p) ≤ l1 p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ptrunc, l1_zero, Grid.l1_nonneg]
  set M := max N (p.natDegree + 1)
  rw [l1_eq_sum_range_of_lt _ ((natDegree_ptrunc_lt hN p).trans_le (le_max_left N _)),
    l1_eq_sum_range_of_lt p (show p.natDegree < M by omega)]
  exact Finset.sum_le_sum fun k _ => by
    rw [coeff_ptrunc]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

lemma aeval_ptrunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {T : E →L[ℂ] E} {N : ℕ}
    (hT : T ^ N = 0) (p : ℂ[X]) : aeval T (ptrunc N p) = aeval T p := by
  have hdvd : X ^ N ∣ p - ptrunc N p := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub, coeff_ptrunc, if_pos hk, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have : aeval T (p - ptrunc N p) = 0 := by
    rw [hq, map_mul, map_pow, aeval_X, hT, zero_mul]
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Gadget

end InvSubset
