/-
InvSubset/IH/Common.lean — definitions that several parts of the development share.

Paper labels: `def:convstep` (Definition 3.1), `thm:towers` (Theorem 3.5), `lem:convlevel` (Lemma 3.4),
`sec:conversion` (Section 6), `lem:cv-roots` (Lemma 6.4), `cor:cv-model` (Corollary 6.5),
`thm:conversion-form` (Theorem 6.8), `subsec:construction` (Section 7.1).

  "f(z) = (1−α) + αz"                                                       (`fPoly`)

  "ρ_n = (1+τ_n)^{1/d_n}", Section 7.1; the first parameter of the conversion step in Lemma 3.4
                                                                            (`rhoPaper`)

  Definition 3.1 and the start of Section 6: for every polynomial p of degree at most d,
  "(L1) max{‖p(S)J − Jp(t)‖, ‖p(S)*J − Jp(t)*‖} ≤ η|p|₁;
   (L2) ‖p(S)‖ ≤ max{‖p(t)‖, ρ^d|p|₁} + η|p|₁ and ‖p(S) − Jp(t)J*‖ ≤ (ρ^d + η)|p|₁;
   (L3) max{‖f(S)^cJ − Jq(t)‖, ‖(f(S)^c)*J − Jq(t)*‖} ≤ η;
   (L4) ‖f(S)^c‖ ≤ max{‖q(t)‖, ρ^{deg q}|q|₁} + η."
  "(L1)–(L4) hold for (S,J,c) with η"                                       (`HoldsL`)

  "At level n we are given the block (K_n,T_n,e_n), of dimension d_n, …; a bilinear form β_n ≠ 0 on
  K_n which is balanced for T_n …; the number θ_n ∈ (0,1]; and the smallest of the reach constants
  chosen so far, μ̄_n"                                                       (`Level`)

Of the project the file imports `StatementAppendix` only, and it does not mention `HTower`.
-/
import StatementAppendix

open Polynomial ContinuousLinearMap

noncomputable section

namespace InvSubset

/-! ### The polynomial `f` -/

/-- The paper's `f(z) = (1−α) + αz`, so that `R = f(T)`. A power `f(S)^c` is written
`aeval S (fPoly α ^ c)`. -/
def fPoly (α : ℝ) : ℂ[X] := C ((1 - α : ℝ) : ℂ) + C ((α : ℝ) : ℂ) * X

/-- `f(T) = (1−α)I + αT`, in the form that `MainTheorem` has. -/
theorem aeval_fPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (α : ℝ) (T : E →L[ℂ] E) :
    aeval T (fPoly α) = ((1 - α : ℝ) : ℂ) • (1 : E →L[ℂ] E) + ((α : ℝ) : ℂ) • T := by
  rw [fPoly, map_add, map_mul, aeval_C, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_one_mul]

/-- `f(ζ) = (1−α) + αζ`, in the form that `exists_many_roots` (Lemma 6.4) has. -/
theorem eval_fPoly (α : ℝ) (ζ : ℂ) : (fPoly α).eval ζ = ((1 - α : ℝ) : ℂ) + (α : ℂ) * ζ := by
  simp [fPoly]

/-- `deg f^c = c`. -/
theorem natDegree_fPoly_pow {α : ℝ} (hα : α ≠ 0) (c : ℕ) : (fPoly α ^ c).natDegree = c := by
  have h1 : (fPoly α).natDegree = 1 := by
    rw [fPoly, add_comm]
    exact natDegree_linear (by exact_mod_cast hα)
  rw [natDegree_pow, h1, mul_one]

/-- `|f^c|₁ = 1`: the coefficients of `f^c` are nonnegative and their sum is `f(1)^c = 1`. -/
theorem l1_fPoly_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : ℕ) : l1 (fPoly α ^ c) = 1 := by
  set g : ℝ[X] := C (1 - α) + C α * X with hg
  have hmap : fPoly α ^ c = (g ^ c).map Complex.ofRealHom := by
    simp [fPoly, hg, Polynomial.map_pow]
  have hg0 : ∀ j, 0 ≤ g.coeff j := by
    intro j
    rw [hg, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    split_ifs <;> simp <;> linarith
  have hgc : ∀ (n j : ℕ), 0 ≤ (g ^ n).coeff j := by
    intro n
    induction n with
    | zero => intro j; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
    | succ n ih =>
      intro j
      rw [pow_succ, coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (ih _) (hg0 _)
  have hsupp : (fPoly α ^ c).support = (g ^ c).support := by
    rw [hmap]
    exact support_map_of_injective _ Complex.ofRealHom.injective
  have h1 : (g ^ c).eval 1 = 1 := by simp [hg]
  rw [l1, hsupp]
  rw [eval_eq_sum, sum_def] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmap, coeff_map, one_pow, mul_one]
  exact (Complex.norm_real _).trans (abs_of_nonneg (hgc c j))

/-! ### The number `ρ` -/

/-- The paper's `ρ = (1+τ)^{1/d}`. -/
def rhoPaper (τ : ℝ) (d : ℕ) : ℝ := (1 + τ) ^ ((d : ℝ)⁻¹)

theorem one_lt_rhoPaper {τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : 1 ≤ d) : 1 < rhoPaper τ d :=
  Real.one_lt_rpow (by linarith) (inv_pos.2 (by exact_mod_cast hd))

theorem rhoPaper_pow {τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : 1 ≤ d) : rhoPaper τ d ^ d = 1 + τ :=
  Real.rpow_inv_natCast_pow (by linarith) (by omega)

/-! ### Conversion steps -/

/-- **"(L1)–(L4) hold for `(S, J, c)` with `η`"** (paper, start of Section 6), for the target `q` and
the number `ρ`. With a block `(E, S, v)` and `c ≥ 1` these are the conditions of Definition 3.1; `S`
need not be nilpotent here. "Degree at most `d`" is `natDegree ≤ d`, which includes `p = 0`. For `q = 0`
the term `ρ^{deg q}|q|₁` is `0`, as in the paper. -/
structure HoldsL {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (α : ℝ) (t : K →L[ℂ] K) (d : ℕ) (S : E →L[ℂ] E) (J : K →ₗᵢ[ℂ] E) (q : ℂ[X]) (c : ℕ)
    (ρ η : ℝ) : Prop where
  /-- (L1), first norm -/
  L1_fwd : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p ∘L J.toContinuousLinearMap - J.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  /-- (L1), second norm -/
  L1_adj : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖adjoint (aeval S p) ∘L J.toContinuousLinearMap -
        J.toContinuousLinearMap ∘L adjoint (aeval t p)‖ ≤ η * l1 p
  /-- (L2), first estimate -/
  L2_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p‖ ≤ max ‖aeval t p‖ (ρ ^ d * l1 p) + η * l1 p
  /-- (L2), second estimate -/
  L2_diff : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval S p - J.toContinuousLinearMap ∘L aeval t p ∘L adjoint J.toContinuousLinearMap‖ ≤
      (ρ ^ d + η) * l1 p
  /-- (L3), first norm -/
  L3_fwd : ‖aeval S (fPoly α ^ c) ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L aeval t q‖ ≤ η
  /-- (L3), second norm -/
  L3_adj : ‖adjoint (aeval S (fPoly α ^ c)) ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L adjoint (aeval t q)‖ ≤ η
  /-- (L4) -/
  L4 : ‖aeval S (fPoly α ^ c)‖ ≤ max ‖aeval t q‖ (ρ ^ q.natDegree * l1 q) + η

/-! ### Levels -/

/-- The data of level `n` (paper, Section 7.1): the block `(K_n, T_n, e_n)` of dimension `d_n`, the
numbers `θ_n` and `μ̄_n`, and a form `β_n` balanced for `T_n`. The normalization `‖e_n‖ = 1` and
`β_n ≠ 0` are not fields; they are stated where they are needed. -/
structure Level where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  d : ℕ
  T : K →L[ℂ] K
  e : K
  isBlock : IsBlock T e d
  θ : ℝ
  θ_pos : 0 < θ
  θ_le_one : θ ≤ 1
  /-- `μ̄_n` -/
  μb : ℝ
  μb_pos : 0 < μb
  β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ
  bal : IsBalanced β T

attribute [instance] Level.nacg Level.ips Level.fd

end InvSubset
