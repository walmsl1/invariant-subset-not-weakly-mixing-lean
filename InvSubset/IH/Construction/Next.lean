/-
InvSubset/IH/Construction/Next.lean — the conversion step (C1), (C2), the choices at one level, the
targets `q_n`, and the recursion over the levels.

Paper labels: `subsec:construction` (Section 7.1), `lem:construction` (Lemma 7.1), `lem:tower` (Lemma 7.2),
`thm:conversion-form` (Theorem 6.8), `lem:convlevel` (Lemma 3.4), `eq:budget` (7.1),
`thm:main` (Theorem 1.1).

Paper (`inverse_hyp.tex`), Section 7.1:

  "Put τ_n = τ_0/(n+1) and δ_n = 2^{−n} for n ≥ 0. The set of all polynomials q ∈ (ℚ+iℚ)[z] with q(1) ≠ 0 is
   countable. For n ≡ 2 (mod 3) choose polynomials q_n in this set such that every element of the set equals
   q_n for infinitely many n. Start with (K_0,T_0,e_0) = (ℂ,0,1), θ_0 = 1, β_0(a,b) = ab (a,b ∈ ℂ)."

  "Conversion steps, n ≡ 2 (mod 3).
   (C1) Choose η_{n+1} ∈ (0, τ_0 2^{−n−1}].
   (C2) Apply Theorem 6.8 to the block (K_n,T_n,e_n) with the form β_K = β_n, to the target q = q_n, and to
     ρ = ρ_n, η = η_{n+1}, δ = δ_n, ε = 2^{−n−3}, c_0 = 1. It gives an integer c ≥ 1, a block (E,S,v), an
     isometry J : K_n → E, and a bilinear form β on E. Put (K_{n+1},T_{n+1},e_{n+1}) = (E,S,v), c_n = c, V_n = J,
     W_n^+ = W_n^− = J^*, θ_{n+1} = θ_n, ν_{n+1} = 6θ_n, β_{n+1} = β."

  Lemma 7.1, first sentence: "The choices (S1)–(S6) and (C1), (C2) can be made in the order listed, at every
   level."

  Proof of Lemma 7.2: "At a conversion level n, the second condition in (7.1) at the level n−1 gives
   ν_{n+1} = 6θ_n ≤ 2^{−n−3}μ̄_{n−1}, and μ̄_n = μ̄_{n−1}". "(S3) at that level gives deg q_n < 3d_{n−1}P^{(n−1)} = d_n".

Lean: Theorem 6.8 is `conversion_form` (`IH/ConvStep.lean`). `exists_convStep` is (C1), (C2); `Level.Good` is what a conversion level needs from the choices made before
it; `exists_next` is the first sentence of Lemma 7.1 for one level. `Params` holds the data fixed before the
construction, `Params.lev` is the sequence of levels, and `Params.stp` the sequence of steps.
Differences from the paper: `DEVIATIONS.md`, IH9.1–IH9.5.
-/
import InvSubset.IH.Construction.Step
import InvSubset.IH.ConvStep
import InvSubset.IH.Tower.ConvLevel

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### The conversion step -/

/-- **The conversion step** (C1), (C2), with Lemma 7.1 and Lemma 7.2 at a level `n ≡ 2 (mod 3)`, from Theorem
6.8. (C1) is `η_{n+1} = ηmax`. -/
theorem exists_convStep {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t) {τ ηmax θ μb : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hηm0 : 0 < ηmax) (hηm1 : ηmax ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hμb : 0 < μb)
    {q : ℂ[X]} (hq : q.eval 1 ≠ 0) (hqd : q.natDegree < d) {n : ℕ} (hn : n % 3 = 2)
    (h6 : 6 * θ ≤ (1 / 2 : ℝ) ^ (n + 3) * μb) :
    ∃ B : Level, ‖B.e‖ = 1 ∧
      Nonempty (HStep α τ ηmax q n t d θ μb β B.T B.d B.θ B.μb B.β) := by
  obtain ⟨B, hBθ, hBμ, J, c, hBe, -, hc1, hcd, hdd, hL, hform, hcompat⟩ :=
    conversion_form hb he hβ hα0 hα1 q hq (one_lt_rhoPaper hτ0 hb.1) hηm0 hηm1
      (show (0 : ℝ) < (1 / 2 : ℝ) ^ n by positivity)
      (show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) by positivity) 1 hθ0 hθ1 hμb
  obtain ⟨-, hH1, ⟨hW, hbes⟩, hH4, h6f, h6a, h6n⟩ :=
    hL.convlevel hb B.isBlock hqd hτ0 hτ1 hηm0 hηm1 hθ0 hcd
  exact ⟨B, hBe, ⟨
    { V := J
      Wp := ContinuousLinearMap.adjoint J.toContinuousLinearMap
      Wm := ContinuousLinearMap.adjoint J.toContinuousLinearMap
      η := ηmax
      ν := 6 * θ
      μ := 1
      c := c
      η_pos := hηm0
      η_le := le_rfl
      ν_pos := by positivity
      μ_pos := one_pos
      ν_le := h6
      μb_le := hBμ.le
      μb_le_μ := fun h => by omega
      H1_fwd := fun p hp => (hH1 p hp).1
      H1_adj := fun p hp => (hH1 p hp).2.1
      H1_norm := fun p hp => (hH1 p hp).2.2
      H2_mono := hdd
      H2_sep := fun h => absurd hn h
      H3_Wp := hW
      H3_Wm := hW
      H3_bessel := hbes
      H4 := by rw [hBθ]; exact hH4
      H5 := fun h => by omega
      one_le_c := fun _ => hc1
      c_le := fun _ => hcd
      H6_fwd := fun _ => h6f
      H6_adj := fun _ => h6a
      H6_norm := fun _ => h6n
      form_sep := fun h => absurd hn h
      form_conv := fun _ => hcompat
      form_norm := hform }⟩⟩

/-! ### The targets -/

lemma countable_QiTargets : QiTargets.Countable := by
  have hc : Countable ℚ[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  refine (Set.countable_range fun x : ℚ[X] × ℚ[X] =>
    x.1.map (algebraMap ℚ ℂ) + C Complex.I * x.2.map (algebraMap ℚ ℂ)).mono ?_
  rintro q ⟨⟨a, b, rfl⟩, -⟩
  exact ⟨(a, b), rfl⟩

lemma one_mem_QiTargets : (1 : ℂ[X]) ∈ QiTargets :=
  ⟨⟨1, 0, by simp⟩, by simp⟩

/-- **The choice of the targets**: a sequence in `{q ∈ (ℚ+iℚ)[z] : q(1) ≠ 0}` in which every element occurs as
`q_n` for infinitely many `n ≡ 2 (mod 3)`. Here `q_n` is a target for every `n`; the values at `n ≢ 2` are not
used. -/
theorem exists_targets : ∃ q : ℕ → ℂ[X], (∀ n, q n ∈ QiTargets) ∧
    ∀ p ∈ QiTargets, {n | n % 3 = 2 ∧ q n = p}.Infinite := by
  obtain ⟨f, hf⟩ := countable_QiTargets.exists_eq_range ⟨1, one_mem_QiTargets⟩
  refine ⟨fun n => f (Nat.unpair (n / 3)).1, fun n => by rw [hf]; exact ⟨_, rfl⟩, fun p hp => ?_⟩
  rw [hf] at hp
  obtain ⟨k, rfl⟩ := hp
  refine Set.infinite_of_forall_exists_gt fun N => ⟨3 * Nat.pair k N + 2, ⟨by omega, ?_⟩, ?_⟩
  · have h3 : (3 * Nat.pair k N + 2) / 3 = Nat.pair k N := by omega
    simp only [h3, Nat.unpair_pair]
  · have := Nat.right_le_pair k N
    omega

/-! ### Levels, and the choices at one level -/

/-- What the next step needs from the level `n`: `‖e_n‖ = 1`; and, for `n ≡ 2`, `deg q_n < d_n` (from (S3) at the
level `n − 1`) and `6θ_n ≤ 2^{−n−3} μ̄_n` (from the second condition of (7.1) at the level `n − 1`). -/
def Level.Good (q : ℕ → ℂ[X]) (n : ℕ) (A : Level) : Prop :=
  ‖A.e‖ = 1 ∧ (n % 3 = 2 → (q n).natDegree < A.d ∧ 6 * A.θ ≤ (1 / 2 : ℝ) ^ (n + 3) * A.μb)

/-- `τ_n = τ_0/(n+1)`. -/
def tauSeq (τ₀ : ℝ) (n : ℕ) : ℝ := τ₀ / (n + 1)

lemma tauSeq_pos {τ₀ : ℝ} (hτ : 0 < τ₀) (n : ℕ) : 0 < tauSeq τ₀ n := by unfold tauSeq; positivity

lemma tauSeq_zero (τ₀ : ℝ) : tauSeq τ₀ 0 = τ₀ := by simp [tauSeq]

lemma tauSeq_anti {τ₀ : ℝ} (hτ : 0 < τ₀) : Antitone (tauSeq τ₀) := fun m n hmn => by
  unfold tauSeq
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  gcongr

lemma tauSeq_le {τ₀ : ℝ} (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (n : ℕ) : tauSeq τ₀ n ≤ 1 :=
  (tauSeq_anti hτ (Nat.zero_le n)).trans (by rwa [tauSeq_zero])

/-- A step from the level `A` (index `n`) to the level `B` (index `n + 1`), with `τ_n = τ_0/(n+1)` and
`η_{n+1} ≤ τ_0 2^{−n−1}`. -/
abbrev Step (α τ₀ : ℝ) (q : ℕ → ℂ[X]) (n : ℕ) (A B : Level) : Type :=
  HStep α (tauSeq τ₀ n) (τ₀ * (1 / 2 : ℝ) ^ (n + 1)) (q n) n A.T A.d A.θ A.μb A.β
    B.T B.d B.θ B.μb B.β

/-- **Lemma 7.1, first sentence**, for one level: the choices (S1)–(S6), respectively (C1), (C2), can be
made. -/
theorem exists_next {α τ₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hτ : 0 < τ₀)
    (hτ1 : τ₀ ≤ 1) {q : ℕ → ℂ[X]} (hq : ∀ n, (q n).eval 1 ≠ 0) (n : ℕ) (A : Level)
    (hA : A.Good q n) : ∃ B : Level, B.Good q (n + 1) ∧ Nonempty (Step α τ₀ q n A B) := by
  have hηm0 : 0 < τ₀ * (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hηm1 : τ₀ * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) hτ1).trans (pow_le_one₀ (by norm_num) (by norm_num))
  by_cases hn : n % 3 = 2
  · obtain ⟨B, hBe, hstep⟩ := exists_convStep hα0 hα1 A.isBlock hA.1 A.bal (tauSeq_pos hτ n)
      (tauSeq_le hτ hτ1 n) hηm0 hηm1 A.θ_pos A.θ_le_one A.μb_pos (hq n) (hA.2 hn).1 hn (hA.2 hn).2
    exact ⟨B, ⟨hBe, fun h => by omega⟩, hstep⟩
  · obtain ⟨Q, θ', μb', β', hN, hθ0, hθ1, hμ, hβ', he', h6, hstep⟩ := exists_sepStep α A.isBlock
      hA.1 A.bal (tauSeq_pos hτ n) (tauSeq_le hτ hτ1 n) hηm0 hηm1 A.θ_pos A.θ_le_one A.μb_pos (q n)
      hn (q (n + 1)).natDegree
    exact ⟨⟨Q.E, 3 * Q.d * Q.P, Q.S, Q.h00, Q.isBlock_S, θ', hθ0, hθ1, μb', hμ, β', hβ'⟩,
      ⟨he', fun h => ⟨hN, h6 (by omega)⟩⟩, hstep⟩

/-! ### The recursion -/

/-- `(ℂ, 0, 1)` is a block of dimension `1`. -/
lemma isBlock_base : IsBlock (0 : ℂ →L[ℂ] ℂ) (1 : ℂ) 1 := by
  refine ⟨le_rfl, finrank_self ℂ, by simp, ?_⟩
  rw [eq_top_iff]
  intro z _
  have h1 : (1 : ℂ) ∈ Submodule.span ℂ
      (Set.range fun i : Fin 1 => ((0 : ℂ →L[ℂ] ℂ) ^ (i : ℕ)) (1 : ℂ)) :=
    Submodule.subset_span ⟨0, by simp⟩
  have h2 := Submodule.smul_mem _ z h1
  rwa [smul_eq_mul, mul_one] at h2

/-- Level `0`: `(K_0,T_0,e_0) = (ℂ,0,1)`, `θ_0 = 1`, `μ̄_0 = 1`, `β_0(a,b) = ab`. -/
def baseLevel : Level where
  K := ℂ
  d := 1
  T := 0
  e := 1
  isBlock := isBlock_base
  θ := 1
  θ_pos := one_pos
  θ_le_one := le_rfl
  μb := 1
  μb_pos := one_pos
  β := LinearMap.mul ℂ ℂ
  bal := fun x y => by simp

/-- What is fixed before the construction: `α ∈ (0, 1/2)`, `τ_0 ∈ (0,1]` and the polynomials `q_n` with
`q_n(1) ≠ 0`. (The condition `1 + 2τ_0 < (1−α)/α` of the paper is used only in the proof of Theorem 1.1.) -/
structure Params where
  α : ℝ
  α_pos : 0 < α
  α_lt : α < 1 / 2
  τ₀ : ℝ
  τ₀_pos : 0 < τ₀
  τ₀_le_one : τ₀ ≤ 1
  q : ℕ → ℂ[X]
  q_eval : ∀ n, (q n).eval 1 ≠ 0

namespace Params

variable (P : Params)

/-- **Lemma 7.1, first sentence**, for the data `P`. -/
lemma exists_next (n : ℕ) (A : Level) (hA : A.Good P.q n) :
    ∃ B : Level, B.Good P.q (n + 1) ∧ Nonempty (Step P.α P.τ₀ P.q n A B) :=
  InvSubset.exists_next P.α_pos P.α_lt P.τ₀_pos P.τ₀_le_one P.q_eval n A hA

/-- The sequence of levels, by recursion with choice. -/
def levelSeq : ∀ n, {A : Level // A.Good P.q n}
  | 0 => ⟨baseLevel, norm_one (α := ℂ), fun h => absurd h (by norm_num)⟩
  | n + 1 =>
    ⟨(P.exists_next n (levelSeq n).1 (levelSeq n).2).choose,
      (P.exists_next n (levelSeq n).1 (levelSeq n).2).choose_spec.1⟩

/-- The level `n` of the construction. -/
def lev (n : ℕ) : Level := (P.levelSeq n).1

lemma lev_good (n : ℕ) : (P.lev n).Good P.q n := (P.levelSeq n).2

/-- The step from level `n` to level `n + 1`. -/
def stp (n : ℕ) : Step P.α P.τ₀ P.q n (P.lev n) (P.lev (n + 1)) :=
  (P.exists_next n (P.levelSeq n).1 (P.levelSeq n).2).choose_spec.2.some

end Params

end InvSubset
