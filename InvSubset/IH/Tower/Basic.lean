/-
InvSubset/IH/Tower/Basic.lean — basic facts on towers, and the conversion data (H6).

Paper labels: `def:tower` (Definition 3.3), `subsec:limit` (Section 3.3), `thm:towers` (Theorem 3.5),
`sec:towers` (Section 3).

Paper (`inverse_hyp.tex`, `sec_towers.tex`):

  Definition 3.3, the data and (H6): "… and, for n ≡ 2 (mod 3), polynomials q_n with deg q_n < d_n and
   integers c_n ≥ 1; such that […]
   (H6) If n ≡ 2 (mod 3), then c_n ≤ d_{n+1},
        max{‖f(T_{n+1})^{c_n}V_n − V_nq_n(T_n)‖, ‖(f(T_{n+1})^{c_n})^*V_n − V_nq_n(T_n)^*‖} ≤ η_{n+1},
        ‖f(T_{n+1})^{c_n}‖ ≤ max{‖q_n(T_n)‖, (1+τ_n)|q_n|₁} + η_{n+1}."

  Section 3.3: "For levels n ≤ m let V_{m,n} = V_{m−1}⋯V_n : K_n → K_m, V_{n,n} = I; these are
   isometries." "We write η̃_n = Σ_{j>n} η_j ≤ 2^{−n} for the tails of the series of the tolerances."

  Theorem 3.5(d): "Suppose that every q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0 equals q_n for infinitely many n."

Lean:
* `HTower.Vmn h : K_n → K_m` for `h : n ≤ m` is the paper's `V_{m,n}`;
* `HTower.etaTail n` is `η̃_n`; `HTower.etaTail_eq` is `η̃_n = η_{n+1} + η̃_{n+1}`;
* `ConvData α 𝔗` is the part of Definition 3.3 that `HTower` leaves out: `q`, `c` and (H6), written with
  `fPoly α`. The values `q n`, `c n` for `n ≢ 2 (mod 3)` are dummies. Together, an `HTower` and a
  `ConvData` are a tower in the sense of Definition 3.3;
* `QiTargets` is `{q ∈ (ℚ+iℚ)[z] : q(1) ≠ 0}`;
* `conjPoly q` is the polynomial with conjugated coefficients, and `q(T)^* = (conjPoly q)(T^*)`.
-/
import InvSubset.IH.Common
import InvSubset.Gadget.Poly

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

namespace HTower

variable (𝔗 : HTower)

/-! ### Dimensions -/

/-- `dim K_n = d_n`. -/
lemma finrank_K (n : ℕ) : finrank ℂ (𝔗.K n) = 𝔗.d n := (𝔗.isBlock n).2.1

lemma one_le_d (n : ℕ) : 1 ≤ 𝔗.d n := (𝔗.isBlock n).1

lemma d_mono : Monotone 𝔗.d := monotone_nat_of_le_succ 𝔗.H2_mono

lemma d_le_of_le {n m : ℕ} (h : n ≤ m) : 𝔗.d n ≤ 𝔗.d m := 𝔗.d_mono h

lemma τ_le_of_le {n m : ℕ} (h : n ≤ m) : 𝔗.τ m ≤ 𝔗.τ n := 𝔗.τ_anti h

/-! ### The isometries `V_{m,n}` -/

/-- The paper's `V_{m,n} = V_{m−1} ⋯ V_n : K_n → K_m`, for `n ≤ m`. -/
def Vmn {n m : ℕ} (h : n ≤ m) : 𝔗.K n →ₗᵢ[ℂ] 𝔗.K m :=
  Nat.leRec (motive := fun m _ => 𝔗.K n →ₗᵢ[ℂ] 𝔗.K m) LinearIsometry.id
    (fun m _ J => (𝔗.V m).comp J) h

@[simp] lemma Vmn_self {n : ℕ} (v : 𝔗.K n) : 𝔗.Vmn (le_refl n) v = v := by
  rw [Vmn, Nat.leRec_self]; rfl

/-- `V_{m+1,n} = V_m V_{m,n}`. -/
lemma Vmn_succ {n m : ℕ} (h : n ≤ m) (v : 𝔗.K n) :
    𝔗.Vmn (Nat.le_succ_of_le h) v = 𝔗.V m (𝔗.Vmn h v) := by
  rw [Vmn, Nat.leRec_succ]; rfl

/-- `V_{k,m} V_{m,n} = V_{k,n}`. -/
lemma Vmn_Vmn {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (v : 𝔗.K n) :
    𝔗.Vmn h' (𝔗.Vmn h v) = 𝔗.Vmn (h.trans h') v := by
  induction k, h' using Nat.le_induction with
  | base => rw [Vmn_self]
  | succ k hk ih => rw [Vmn_succ _ hk, ih, ← Vmn_succ]

/-- `V_{n+1,n} = V_n`. -/
lemma Vmn_one (n : ℕ) (v : 𝔗.K n) : 𝔗.Vmn (Nat.le_succ n) v = 𝔗.V n v := by
  have := 𝔗.Vmn_succ (le_refl n) v
  rwa [Vmn_self] at this

/-! ### The tails `η̃_n` -/

/-- The paper's `η̃_n = Σ_{j>n} η_j`. -/
def etaTail (n : ℕ) : ℝ := ∑' j : ℕ, 𝔗.η (n + 1 + j)

lemma η_nonneg_tail (n j : ℕ) : 0 ≤ 𝔗.η (n + 1 + j) := by
  rw [show n + 1 + j = (n + j) + 1 by ring]; exact (𝔗.η_pos _).le

lemma η_le_tail (n j : ℕ) : 𝔗.η (n + 1 + j) ≤ (1 / 2 : ℝ) ^ (n + 1 + j) := by
  rw [show n + 1 + j = (n + j) + 1 by ring]; exact 𝔗.η_le _

lemma hasSum_half_tail (n : ℕ) :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (n + 1 + j)) ((1 / 2 : ℝ) ^ n) := by
  have := (hasSum_geometric_two).mul_left ((1 / 2 : ℝ) ^ (n + 1))
  convert this using 1
  · ext j; rw [pow_add]
  · rw [pow_succ]; ring

lemma summable_etaTail (n : ℕ) : Summable fun j : ℕ => 𝔗.η (n + 1 + j) :=
  Summable.of_nonneg_of_le (𝔗.η_nonneg_tail n) (𝔗.η_le_tail n) (hasSum_half_tail n).summable

lemma etaTail_nonneg (n : ℕ) : 0 ≤ 𝔗.etaTail n := tsum_nonneg (𝔗.η_nonneg_tail n)

/-- `η̃_n ≤ 2^{−n}`. -/
lemma etaTail_le (n : ℕ) : 𝔗.etaTail n ≤ (1 / 2 : ℝ) ^ n :=
  ((𝔗.summable_etaTail n).tsum_le_tsum (𝔗.η_le_tail n) (hasSum_half_tail n).summable).trans_eq
    (hasSum_half_tail n).tsum_eq

lemma etaTail_le_one (n : ℕ) : 𝔗.etaTail n ≤ 1 :=
  (𝔗.etaTail_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- `η̃_n = η_{n+1} + η̃_{n+1}`. -/
lemma etaTail_eq (n : ℕ) : 𝔗.etaTail n = 𝔗.η (n + 1) + 𝔗.etaTail (n + 1) := by
  rw [etaTail, (𝔗.summable_etaTail n).tsum_eq_zero_add, etaTail]
  congr 1
  exact tsum_congr fun j => by congr 1; ring

lemma etaTail_anti : Antitone 𝔗.etaTail :=
  antitone_nat_of_succ_le fun n => by rw [𝔗.etaTail_eq n]; linarith [𝔗.η_pos n]

lemma tendsto_etaTail : Tendsto 𝔗.etaTail atTop (𝓝 0) :=
  squeeze_zero 𝔗.etaTail_nonneg 𝔗.etaTail_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- `Σ_{j=1}^n η_j = η̃_0 − η̃_n`. -/
lemma sum_η_eq (n : ℕ) : ∑ j ∈ Finset.range n, 𝔗.η (j + 1) = 𝔗.etaTail 0 - 𝔗.etaTail n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, 𝔗.etaTail_eq n]; ring

end HTower

/-! ### The conversion data: `q_n`, `c_n` and (H6) -/

/-- **Definition 3.3, the data `q_n`, `c_n` and (H6)**, for a tower `𝔗` that satisfies (H1)–(H5). As in the
paper, nothing is required at the levels `n ≢ 2 (mod 3)`. -/
structure ConvData (α : ℝ) (𝔗 : HTower) where
  q : ℕ → ℂ[X]
  c : ℕ → ℕ
  /-- `deg q_n < d_n` -/
  deg_q : ∀ n, n % 3 = 2 → (q n).natDegree < 𝔗.d n
  one_le_c : ∀ n, n % 3 = 2 → 1 ≤ c n
  /-- (H6), first inequality: `c_n ≤ d_{n+1}` -/
  c_le : ∀ n, n % 3 = 2 → c n ≤ 𝔗.d (n + 1)
  /-- (H6), first norm: `‖f(T_{n+1})^{c_n}V_n − V_nq_n(T_n)‖ ≤ η_{n+1}` -/
  H6_fwd : ∀ n, n % 3 = 2 →
    ‖aeval (𝔗.T (n + 1)) (fPoly α ^ c n) ∘L (𝔗.V n).toContinuousLinearMap -
        (𝔗.V n).toContinuousLinearMap ∘L aeval (𝔗.T n) (q n)‖ ≤ 𝔗.η (n + 1)
  /-- (H6), second norm: `‖(f(T_{n+1})^{c_n})^*V_n − V_nq_n(T_n)^*‖ ≤ η_{n+1}` -/
  H6_adj : ∀ n, n % 3 = 2 →
    ‖ContinuousLinearMap.adjoint (aeval (𝔗.T (n + 1)) (fPoly α ^ c n)) ∘L
          (𝔗.V n).toContinuousLinearMap -
        (𝔗.V n).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval (𝔗.T n) (q n))‖ ≤
      𝔗.η (n + 1)
  /-- (H6), second line: `‖f(T_{n+1})^{c_n}‖ ≤ max{‖q_n(T_n)‖, (1+τ_n)|q_n|₁} + η_{n+1}` -/
  H6_norm : ∀ n, n % 3 = 2 →
    ‖aeval (𝔗.T (n + 1)) (fPoly α ^ c n)‖ ≤
      max ‖aeval (𝔗.T n) (q n)‖ ((1 + 𝔗.τ n) * l1 (q n)) + 𝔗.η (n + 1)

/-! ### The targets -/

/-- The targets of Theorem 3.5(d): the polynomials `q ∈ (ℚ+iℚ)[z]` with `q(1) ≠ 0`. An element of
`(ℚ+iℚ)[z]` is written `a + ib` with `a, b ∈ ℚ[z]`. -/
def QiTargets : Set ℂ[X] :=
  {q | (∃ a b : ℚ[X], q = a.map (algebraMap ℚ ℂ) + C Complex.I * b.map (algebraMap ℚ ℂ)) ∧
    q.eval 1 ≠ 0}

/-! ### Polynomials in `T` and in `T^*` -/

/-- The polynomial with conjugated coefficients. -/
def conjPoly (q : ℂ[X]) : ℂ[X] := q.map (starRingEnd ℂ)

lemma conjPoly_conjPoly (q : ℂ[X]) : conjPoly (conjPoly q) = q := by
  ext n
  simp [conjPoly, coeff_map]

/-- `q(T)^* = (conjPoly q)(T^*)`: the operators `q(T)^*` are the polynomials in `T^*`. -/
lemma aeval_adjoint_conjPoly {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (q : ℂ[X]) :
    aeval (ContinuousLinearMap.adjoint T) (conjPoly q) = ContinuousLinearMap.adjoint (aeval T q) := by
  simp only [← ContinuousLinearMap.star_eq_adjoint]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [conjPoly, Polynomial.map_add, map_add, star_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    simp only [conjPoly, Polynomial.map_monomial, aeval_monomial, star_mul, star_pow]
    rw [← algebraMap_star_comm, (Algebra.commutes _ _)]
    rfl

/-- The adjoint of a power. -/
lemma adjoint_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (k : ℕ) :
    ContinuousLinearMap.adjoint (T ^ k) = ContinuousLinearMap.adjoint T ^ k := by
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_pow]

/-- "`‖p(A)‖ ≤ |p|₁ max{1, ‖A‖}^i` for every operator `A` if `deg p ≤ i`" (start of Section 3). -/
lemma norm_aeval_le_l1_mul_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {p : ℂ[X]} {i : ℕ} (hp : p.natDegree ≤ i) :
    ‖aeval A p‖ ≤ l1 p * max 1 ‖A‖ ^ i := by
  rw [mul_comm]
  refine Gadget.norm_aeval_le_mul_l1 A (d := i + 1) (fun k hk => ?_) (Nat.lt_succ_of_le hp)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ (le_max_left _ _))
  · calc ‖A ^ k‖ ≤ ‖A‖ ^ k := norm_pow_le' A hk0
      _ ≤ max 1 ‖A‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k
      _ ≤ max 1 ‖A‖ ^ i := pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 hk)

end InvSubset
