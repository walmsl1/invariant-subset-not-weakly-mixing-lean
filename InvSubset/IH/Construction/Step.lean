/-
InvSubset/IH/Construction/Step.lean — the record of one step `K_n ⇝ K_{n+1}` of the
construction, and the separation step (S1)–(S6).

Paper labels: `subsec:construction` (Section 7.1), `lem:construction` (Lemma 7.1), `lem:tower` (Lemma 7.2),
`def:tower` (Definition 3.3), `prop:gadget` (Proposition 4.6), `prop:gadgetform` (Proposition 5.5),
`lem:gadgetcompat` (Lemma 5.4), `eq:budget` (7.1), `eq:S3` (7.2), `eq:S4` (7.3),
`thm:conversion-form` (Theorem 6.8).

Paper (`inverse_hyp.tex`), Section 7.1:

  "At level n we are given the block (K_n,T_n,e_n), of dimension d_n, […]; a bilinear form β_n ≠ 0 on K_n
   which is balanced for T_n, with symbol ψ^{(n)}; the number θ_n ∈ (0,1]; and the smallest of the reach
   constants chosen so far, μ̄_n = min({1} ∪ {μ_{n₀+1} : 0 ≤ n₀ < n, n₀ ≡ 0 (mod 3)}). Put
   ρ_n = (1+τ_n)^{1/d_n}, B_n = max{1+τ_n, max_{0≤k<d_n} ‖T_n^k‖}.
   Separation steps, n ≡ 0 or 1 (mod 3).
   (S1) Choose λ_n ≥ 2 and then η_{n+1} ∈ (0, τ_0 2^{−n−1}] such that the numbers θ_{n+1} = 2θ_n/λ_n,
     ϖ_n = (3B_n+2)/λ_n + η_{n+1}B_n/2, ν_{n+1} = 4θ_n[(B_n+1)ϖ_n + η_{n+1}B_n] satisfy (7.1)
     ν_{n+1} ≤ 2^{−n−3}μ̄_n, and 6θ_{n+1} ≤ 2^{−n−4}μ̄_n if n ≡ 1 (mod 3).
   (S2) Fix u_n ∈ (0,1) and an integer P_0^{(n)} ≥ max{2d_n, d_n+2} which satisfy the conditions imposed on
     u and P_0 in Proposition 4.6 […] for the block (K_n,T_n,e_n) and for τ = τ_n, η = η_{n+1}, λ = λ_n.
   (S3) Choose an integer P^{(n)} ≥ P_0^{(n)}, with 3d_nP^{(n)} > deg q_{n+1} if n ≡ 1 (mod 3), so large that
     (7.2) 2d_n²w̄_nχ̄_n/(u_n²ρ_n^{P^{(n)}−d_n+1}) ≤ (δ_n/2)‖β_n‖, where χ̄_n = λ_n^{d_n−1} max_m |ψ^{(n)}_m|,
     w̄_n = max{κ_n, (1+λ_n)/u_n, u_n^{−2}}.
   (S4) Choose ε_n ∈ (0,1] with (7.3) ε_n(u_n³+1)d_nP^{(n)}w̄_n²χ̄_n ≤ (δ_n/2)‖β_n‖.
   (S5) Let (E,S,J_−e_n) be the block of the grid 𝒢_{ε_n} […]. Put (K_{n+1},T_{n+1},e_{n+1}) = (E,S,J_−e_n),
     V_n = (J_−+J_+)/√2, W_n^± = √2 J_±^*, and let β_{n+1} be the row form of 𝒢_{ε_n} […] built from β_K = β_n.
   (S6) If n ≡ 0 (mod 3), let μ_{n+1} be a number μ as in Proposition 4.6(e) for θ' = θ_{n+1}."

  Proof of Lemma 7.1, "A separation level": "‖β_{n+1}‖ ≤ ‖β_n‖ + (δ_n/2)‖β_n‖ + (δ_n/2)‖β_n‖ =
   (1+δ_n)‖β_n‖." Here δ_n = 2^{−n}.

  Proof of Lemma 7.2, (H1) at a separation level: "DV = Vt and D^*V = Vt^*, and therefore p(D)V = Vp(t) and
   p(D)^*V = Vp(t)^* for every polynomial p. […] ‖p(S)V−Vp(t)‖ = ‖(p(S)−p(D))V‖ ≤ η_{n+1}|p|₁, […]"

Lean: `HStep` collects, for one `n`, the conditions of Definition 3.3 (`HTower`, `ConvData`) that relate level
`n` to level `n+1`, together with Lemma 7.1(b) for that `n`, the bound `‖β_{n+1}‖ ≤ (1+δ_n)‖β_n‖` and the
bookkeeping of `μ̄`. It is stated for unbundled spaces, so that no dependent types occur in the steps.
`exists_sepStep` is the separation step; the conversion step is in `Next.lean`.
Differences from the paper: `DEVIATIONS.md`, IH9.1–IH9.3.
-/
import InvSubset.IH.Tower.Basic
import InvSubset.Blocks.Hankel
import InvSubset.Blocks.MatrixNorm
import InvSubset.Gadget.Split
import InvSubset.Gadget.Reach
import InvSubset.Forms.Separation

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### The record of one step -/

/-- **One step of the construction**: (H1)–(H6) of Definition 3.3 at the index `n` (without the tail
condition of (H4)), the budget `ν_{n+1} ≤ 2^{−n−3} μ̄_n`, the recursion for `μ̄`, and Lemma 7.1(b) with the bound
`‖β_{n+1}‖ ≤ (1+2^{−n})‖β_n‖` at the index `n`. Here `(K, t, d, θ, μb, β)` are the data of level `n`
(`μb = μ̄_n`), `(K', t', …)` those of level `n + 1`, `τ = τ_n`, `ηmax = τ₀2^{−n−1}` and `q = q_n`. -/
structure HStep (α τ ηmax : ℝ) (q : ℂ[X]) (n : ℕ) {K K' : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [FiniteDimensional ℂ K']
    (t : K →L[ℂ] K) (d : ℕ) (θ μb : ℝ) (β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ)
    (t' : K' →L[ℂ] K') (d' : ℕ) (θ' μb' : ℝ) (β' : K' →ₗ[ℂ] K' →ₗ[ℂ] ℂ) where
  V : K →ₗᵢ[ℂ] K'
  Wp : K' →L[ℂ] K
  Wm : K' →L[ℂ] K
  /-- `η_{n+1}` -/
  η : ℝ
  /-- `ν_{n+1}` -/
  ν : ℝ
  /-- `μ_{n+1}` (meaningful for `n ≡ 0`) -/
  μ : ℝ
  /-- `c_n` (meaningful for `n ≡ 2`) -/
  c : ℕ
  η_pos : 0 < η
  η_le : η ≤ ηmax
  ν_pos : 0 < ν
  μ_pos : 0 < μ
  ν_le : ν ≤ (1 / 2 : ℝ) ^ (n + 3) * μb
  μb_le : μb' ≤ μb
  μb_le_μ : n % 3 = 0 → μb' ≤ μ
  /-- (H1) -/
  H1_fwd : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval t' p ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L aeval t p‖ ≤ η * l1 p
  H1_adj : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖ContinuousLinearMap.adjoint (aeval t' p) ∘L V.toContinuousLinearMap -
        V.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval t p)‖ ≤ η * l1 p
  H1_norm : ∀ p : ℂ[X], p.natDegree ≤ d →
    ‖aeval t' p‖ ≤ max ‖aeval t p‖ ((1 + τ) * l1 p) + η * l1 p
  /-- (H2): `d_{n+1} ≥ d_n`, and `d_{n+1} ≥ 3d_n` at the separation levels -/
  H2_mono : d ≤ d'
  H2_sep : n % 3 ≠ 2 → 3 * d ≤ d'
  /-- (H3) -/
  H3_Wp : ∀ v : K, Wp (V v) = v
  H3_Wm : ∀ v : K, Wm (V v) = v
  H3_bessel : ∀ v : K', (‖Wp v‖ ^ 2 + ‖Wm v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- (H4), first sentence -/
  H4 : ∀ pp pm : ℂ[X], pp ∈ Tests t d θ → pm ∈ Tests t d θ → ∃ g ∈ Tests t' d' θ',
    ‖aeval t' g - (1 / 2 : ℂ) •
        (ContinuousLinearMap.adjoint Wp ∘L aeval t pp ∘L Wp +
          ContinuousLinearMap.adjoint Wm ∘L aeval t pm ∘L Wm)‖ ≤ ν
  /-- (H5) -/
  H5 : n % 3 = 0 → ∀ v w : K', ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm v‖ → 1 / 2 ≤ ‖Wp w‖ →
    ∃ g ∈ Tests t' d' θ', μ ≤ (⟪w, aeval t' g v⟫_ℂ).re
  /-- (H6) -/
  one_le_c : n % 3 = 2 → 1 ≤ c
  c_le : n % 3 = 2 → c ≤ d'
  H6_fwd : n % 3 = 2 →
    ‖aeval t' (fPoly α ^ c) ∘L V.toContinuousLinearMap -
        V.toContinuousLinearMap ∘L aeval t q‖ ≤ η
  H6_adj : n % 3 = 2 →
    ‖ContinuousLinearMap.adjoint (aeval t' (fPoly α ^ c)) ∘L V.toContinuousLinearMap -
        V.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval t q)‖ ≤ η
  H6_norm : n % 3 = 2 →
    ‖aeval t' (fPoly α ^ c)‖ ≤ max ‖aeval t q‖ ((1 + τ) * l1 q) + η
  /-- Lemma 7.1(b) at a separation level: `β_{n+1}(V_n x, V_n y) = β_n(x, y)` -/
  form_sep : n % 3 ≠ 2 → ∀ x y : K, β' (V x) (V y) = β x y
  /-- Lemma 7.1(b) at a conversion level, in the form in which Theorem 6.8(c) gives it -/
  form_conv : n % 3 = 2 → ∀ x y : K, ‖β' (V x) (V y) - β x y‖ ≤
    ((1 / 2 : ℝ) ^ (n + 3) + η / 5 * (1 + (1 / 2 : ℝ) ^ n) * formNorm β) * ‖x‖ * ‖y‖
  /-- `‖β_{n+1}‖ ≤ (1+δ_n)‖β_n‖`, `δ_n = 2^{−n}` -/
  form_norm : formNorm β' ≤ (1 + (1 / 2 : ℝ) ^ n) * formNorm β

/-! ### Choices of parameters -/

/-- A small `x ∈ (0, m]` with `c x ≤ ε`. -/
lemma exists_small {c ε m : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hm : 0 < m) :
    ∃ x, 0 < x ∧ x ≤ m ∧ c * x ≤ ε := by
  refine ⟨min m (ε / (c + 1)), lt_min hm (by positivity), min_le_left _ _, ?_⟩
  calc c * min m (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) :=
        mul_le_mul (by linarith) (min_le_right _ _) (lt_min hm (by positivity)).le (by linarith)
    _ = ε := by field_simp

/-- A large `x ≥ m` with `c / x ≤ ε`. -/
lemma exists_large {c ε : ℝ} (hε : 0 < ε) (m : ℝ) :
    ∃ x₀, ∀ x, x₀ ≤ x → m ≤ x ∧ c / x ≤ ε := by
  have h : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop m).and (h.eventually (ge_mem_nhds hε)))
  exact ⟨x₀, hx₀⟩

/-- **(S1)**, (7.1): first `λ → ∞`, then `η → 0`. -/
lemma exists_lam_eta {θ B ε₁ ε₂ ηmax : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hη : 0 < ηmax) :
    ∃ lam η : ℝ, 2 ≤ lam ∧ 0 < η ∧ η ≤ ηmax ∧
      4 * θ * ((B + 1) * ((3 * B + 2) / lam + η * B / 2) + η * B) ≤ ε₁ ∧
      6 * (2 * θ / lam) ≤ ε₂ := by
  obtain ⟨x₁, h₁⟩ := exists_large (c := 4 * θ * (B + 1) * (3 * B + 2)) (half_pos hε₁) 2
  obtain ⟨x₂, h₂⟩ := exists_large (c := 12 * θ) hε₂ 2
  obtain ⟨η, hη0, hηm, hη1⟩ := exists_small (c := 4 * θ * ((B + 1) * B / 2 + B))
    (by positivity) (half_pos hε₁) hη
  refine ⟨max x₁ x₂, η, (h₁ _ (le_max_left _ _)).1, hη0, hηm, ?_, ?_⟩
  · have := (h₁ _ (le_max_left x₁ x₂)).2
    calc _ = 4 * θ * (B + 1) * (3 * B + 2) / max x₁ x₂ + 4 * θ * ((B + 1) * B / 2 + B) * η := by
          ring
      _ ≤ ε₁ := by linarith
  · calc _ = 12 * θ / max x₁ x₂ := by ring
      _ ≤ ε₂ := (h₂ _ (le_max_right _ _)).2

/-- `x / (g ρ^{x−k+1}) → 0` with a factor `x`: the crude counts of (S3). -/
lemma tendsto_crude {ρ : ℝ} (hρ : 1 < ρ) (a C g : ℝ) (k : ℕ) :
    Tendsto (fun x : ℕ => (a * x) * (C / (g * ρ ^ (x - k + 1)))) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hρ).const_mul (a * C * ρ ^ k / (g * ρ))
  simp only [mul_zero, pow_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with x hx
  have hρ0 : ρ ≠ 0 := by positivity
  have : ρ ^ x = ρ ^ (x - k) * ρ ^ k := by rw [← pow_add, Nat.sub_add_cancel hx]
  rw [this, pow_succ]
  by_cases hg : g = 0
  · simp [hg]
  · field_simp

/-- `u⁶ρ^{x−1} → ∞`: the choice of `P₀` in (S2). -/
lemma tendsto_rho_pow {ρ u : ℝ} (hρ : 1 < ρ) (hu : 0 < u) :
    Tendsto (fun x : ℕ => u ^ 6 * ρ ^ (x - 1)) atTop atTop :=
  ((tendsto_pow_atTop_atTop_of_one_lt hρ).comp (tendsto_sub_atTop_nat 1)).const_mul_atTop
    (by positivity)

/-- `B = 1 + τ + Σ_{k<d} ‖t^k‖` satisfies `1 + τ ≤ B` and `‖t^k‖ ≤ B` for `k < d`. -/
lemma exists_B {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (t : K →L[ℂ] K) (d : ℕ)
    {τ : ℝ} (hτ : 0 < τ) : ∃ B : ℝ, 1 + τ ≤ B ∧ ∀ k < d, ‖t ^ k‖ ≤ B := by
  have h0 : 0 ≤ ∑ k ∈ Finset.range d, ‖t ^ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + τ + ∑ k ∈ Finset.range d, ‖t ^ k‖, by linarith, fun k hk => ?_⟩
  have : ‖t ^ k‖ ≤ ∑ k ∈ Finset.range d, ‖t ^ k‖ :=
    Finset.single_le_sum (f := fun k => ‖t ^ k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hk)
  linarith

/-- An isometry `K → ℂ^d`, `d = dim K`. -/
lemma exists_isometry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {d : ℕ} (hd : finrank ℂ K = d) :
    Nonempty (K →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :=
  ⟨((stdOrthonormalBasis ℂ K).reindex (finCongr hd)).repr.toLinearIsometry⟩

/-! ### The separation step -/

open Gadget

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- `½ Σ_± (W^±)^* A_± W^± = Σ_± J_± A_± J_±^*` (proof of Lemma 7.2, (H4)). -/
lemma Gadget.SepParams.half_sum_W (Q : SepParams K) (Ap Am : K →L[ℂ] K) :
    (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint Q.Wp ∘L Ap ∘L Q.Wp +
        ContinuousLinearMap.adjoint Q.Wm ∘L Am ∘L Q.Wm) =
      Q.Jp ∘L Ap ∘L ContinuousLinearMap.adjoint Q.Jp +
        Q.Jm ∘L Am ∘L ContinuousLinearMap.adjoint Q.Jm := by
  have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have key : ∀ (J : K →L[ℂ] Q.E) (A : K →L[ℂ] K),
      ContinuousLinearMap.adjoint ((Real.sqrt 2 : ℂ) • ContinuousLinearMap.adjoint J) ∘L A ∘L
        ((Real.sqrt 2 : ℂ) • ContinuousLinearMap.adjoint J) =
      (2 : ℂ) • (J ∘L A ∘L ContinuousLinearMap.adjoint J) := by
    intro J A
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      smul_smul, hs]
  rw [SepParams.Wp, SepParams.Wm, key, key, ← smul_add, smul_smul]
  norm_num

omit [FiniteDimensional ℂ K] in
/-- `p(A)V = Vp(t)` for every polynomial `p`, if `AV = Vt`. -/
lemma aeval_comp_of_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} {t : K →L[ℂ] K} {V : K →L[ℂ] E} (h : A ∘L V = V ∘L t) (p : ℂ[X]) :
    aeval A p ∘L V = V ∘L aeval t p := by
  have hpow : ∀ k : ℕ, (A ^ k) ∘L V = V ∘L (t ^ k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      calc (A ^ (k + 1)) ∘L V = (A ^ k) ∘L (A ∘L V) := by rw [pow_succ]; rfl
        _ = ((A ^ k) ∘L V) ∘L t := by rw [h]; rfl
        _ = V ∘L (t ^ (k + 1)) := by rw [ih, pow_succ]; rfl
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hr]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, aeval_X_pow, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_one_mul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hpow]

omit [FiniteDimensional ℂ K] in
/-- The norm of a composition with an isometry on the right. -/
lemma opNorm_comp_isometry_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (A : E →L[ℂ] F) (J : K →ₗᵢ[ℂ] E) :
    ‖A ∘L J.toContinuousLinearMap‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) J.norm_toContinuousLinearMap_le)

/-- (H1), first line, at a separation level (proof of Lemma 7.2): if `DV = Vt`, `D^*V = Vt^*` and
`‖p(S) − p(D)‖ ≤ M`, then `‖p(S)V − Vp(t)‖ ≤ M` and `‖p(S)^*V − Vp(t)^*‖ ≤ M`. -/
lemma H1_of_comparison {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S D : E →L[ℂ] E} {t : K →L[ℂ] K} (V : K →ₗᵢ[ℂ] E)
    (h : D ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L t)
    (h' : ContinuousLinearMap.adjoint D ∘L V.toContinuousLinearMap =
      V.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint t)
    {p : ℂ[X]} {M : ℝ} (hM : ‖aeval S p - aeval D p‖ ≤ M) :
    ‖aeval S p ∘L V.toContinuousLinearMap - V.toContinuousLinearMap ∘L aeval t p‖ ≤ M ∧
      ‖ContinuousLinearMap.adjoint (aeval S p) ∘L V.toContinuousLinearMap -
        V.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval t p)‖ ≤ M := by
  constructor
  · rw [← aeval_comp_of_comp h p, ← ContinuousLinearMap.sub_comp]
    exact (opNorm_comp_isometry_le _ V).trans hM
  · rw [← aeval_adjoint_conjPoly t p, ← aeval_comp_of_comp h' (conjPoly p),
      aeval_adjoint_conjPoly D p, ← ContinuousLinearMap.sub_comp, ← map_sub]
    refine (opNorm_comp_isometry_le _ V).trans ?_
    rwa [LinearIsometryEquiv.norm_map]

/-- The cyclic vector `J_−e` of the new block is a unit vector if `e` is one. -/
lemma Gadget.SepParams.norm_h00 (Q : SepParams K) (he : ‖Q.e‖ = 1) : ‖Q.h00‖ = 1 := by
  have h := Q.mg.chain_copy (g := 0) (i := 0) (by norm_num) Q.isBlock.1
  have hs : (Q.mg.s 0 : ℂ) = 1 := by
    have : Q.mg.s 0 = 1 := Q.s_zero'
    rw [this]; simp
  rw [zero_mul, hs, one_smul, pow_zero, one_apply_eq_self] at h
  rw [SepParams.h00, h, Q.mg.norm_Jg (by norm_num)]
  exact he

/-- **The separation step** (S1)–(S6), with Lemma 7.1 and Lemma 7.2 at a level `n ≢ 2 (mod 3)`. `N` is any
number that `d_{n+1}` has to exceed (`N = deg q_{n+1}`). The hypothesis `β ≠ 0` of the paper is not needed. -/
theorem exists_sepStep (α : ℝ) {t : K →L[ℂ] K} {e : K} {d : ℕ} (hb : IsBlock t e d) (he : ‖e‖ = 1)
    {β : K →ₗ[ℂ] K →ₗ[ℂ] ℂ} (hβ : IsBalanced β t) {τ ηmax θ μb : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hηm0 : 0 < ηmax) (hηm1 : ηmax ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hμb : 0 < μb)
    (q : ℂ[X]) {n : ℕ} (hn : n % 3 ≠ 2) (N : ℕ) :
    ∃ (Q : SepParams K) (θ' μb' : ℝ) (β' : Q.E →ₗ[ℂ] Q.E →ₗ[ℂ] ℂ),
      N < 3 * Q.d * Q.P ∧ 0 < θ' ∧ θ' ≤ 1 ∧ 0 < μb' ∧ IsBalanced β' Q.S ∧ ‖Q.h00‖ = 1 ∧
      (n % 3 = 1 → 6 * θ' ≤ (1 / 2 : ℝ) ^ (n + 4) * μb') ∧
      Nonempty (HStep α τ ηmax q n t d θ μb β Q.S (3 * Q.d * Q.P) θ' μb' β') := by
  have hd1 : 1 ≤ d := hb.1
  have hκ : 0 ≤ hb.kappa := hb.kappa_nonneg
  have hκ' : 0 ≤ hb.kappa' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨B, hB1, hBt⟩ := exists_B t d hτ0
  have hB0 : 0 < B := by linarith
  -- (S1)
  have hε₁ : 0 < (1 / 2 : ℝ) ^ (n + 3) * μb := by positivity
  have hε₂ : 0 < (1 / 2 : ℝ) ^ (n + 4) * μb := by positivity
  obtain ⟨lam, η, hlam, hη0, hηm, hbud, hbud2⟩ := exists_lam_eta hθ0 hB0.le hε₁ hε₂ hηm0
  have hlam0 : 0 < lam := by linarith
  have hη1 : η ≤ 1 := hηm.trans hηm1
  have hρ1 := one_lt_rhoPaper hτ0 hd1
  have hρd := (rhoPaper_pow hτ0 hd1).le
  set ρ := rhoPaper τ d
  -- (S2): `u`
  have hC1 : 0 ≤ (6 * (d : ℝ) - 1) * max ((1 + τ) * hb.kappa) ((1 + τ) * (1 + lam)) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    exact mul_nonneg (by linarith) (le_trans (by positivity) (le_max_left _ _))
  have hC2 : 0 ≤ 2 * (2 * hb.kappa * (3 + hb.kappa') +
      2 * (d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + hb.kappa')) := by positivity
  obtain ⟨u₁, hu₁0, hu₁1, hu₁⟩ := exists_small hC1
    (show 0 < η / (2 * ((d : ℝ) + 1) * B ^ 2) by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨u, hu0, huu, hu₂⟩ := exists_small hC2 one_pos hu₁0
  have hu₁' := (mul_le_mul_of_nonneg_left huu hC1).trans hu₁
  have hu1 : u < 1 := by linarith
  -- the symbol and its constants: `|ψ_m| = |β(e, t^m e)| ≤ ‖β‖κ'`
  set ψ := symbolOf β t e
  have hN0 : 0 ≤ formNorm β := formNorm_nonneg β
  have hΨ : ∀ m < d, ‖ψ m‖ ≤ formNorm β * hb.kappa' := fun m hm => by
    refine (norm_apply_le_formNorm β e ((t ^ m) e)).trans ?_
    rw [he, mul_one]
    exact mul_le_mul_of_nonneg_left (hb.norm_pow_apply_le_kappa' ⟨m, hm⟩) hN0
  set Λ : ℝ := max hb.kappa (max ((1 + lam) / u) (1 / u ^ 2))
  set χ : ℝ := lam ^ (d - 1) * hb.kappa'
  have hχ0 : 0 ≤ χ := by positivity
  have hδ : 0 < (1 / 2 : ℝ) ^ n / 2 := by positivity
  -- (S2), (S3): `P`, without the factor `‖β‖` on both sides
  obtain ⟨P, ⟨hPN, hPd⟩, hM0, hPform⟩ := (((eventually_ge_atTop (N + 1)).and
    (eventually_ge_atTop (2 * d + 2))).and
    (((tendsto_rho_pow hρ1 hu0).eventually_ge_atTop ((1 + lam) ^ d * (hb.kappa' + 1))).and
    ((tendsto_crude hρ1 (d : ℝ) (Λ * χ) (u ^ 2) d).eventually (ge_mem_nhds hδ)))).exists
  -- (S4): `ε`, without the factor `‖β‖` on both sides
  obtain ⟨ε, hε0, hε1, hεform⟩ := exists_small
    (show 0 ≤ (u ^ 3 + 1) * (((d * P : ℕ) : ℝ) * (Λ ^ 2 * χ)) by positivity) hδ one_pos
  obtain ⟨U⟩ := exists_isometry hb.2.1
  -- (S5)
  let Q : SepParams K :=
    { t := t, e := e, d := d, isBlock := hb, lam := lam, u := u, ρ := ρ, P := P, ε := ε,
      Um := U, Up := U, U0 := U, two_le_lam := hlam, u_pos := hu0, u_lt_one := hu1,
      one_lt_ρ := hρ1, P_ge := by omega, ε_pos := hε0, ε_le_one := hε1 }
  have hP2 : 2 * Q.d ≤ Q.P := show 2 * d ≤ P by omega
  have hLP : MGData.LowPowersConcl Q.mg.grid τ η :=
    Q.lowPowers hτ0 hτ1 hη1 hρd hB1 hBt hu₁' (P0 := P) hM0 le_rfl
  have hβψ : β = hankelForm Q.isBlock ψ := hβ.eq_hankelForm hb
  have hθ'0 : 0 < 2 * θ / lam := by positivity
  have hθ'1 : 2 * θ / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
  have h3d : 3 * d ≤ 3 * Q.d * Q.P := by
    show 3 * d ≤ 3 * d * P
    exact Nat.le_mul_of_pos_right _ (by omega)
  -- (S6)
  obtain ⟨μ, hμ0, hμ⟩ := Q.reach hθ'0
  have hNd : N < 3 * Q.d * Q.P := by
    show N < 3 * d * P
    have : 1 * P ≤ 3 * d * P := Nat.mul_le_mul_right _ (by omega)
    omega
  have hχ : Q.sepχ (formNorm β * hb.kappa') = formNorm β * χ := by
    show lam ^ (d - 1) * (formNorm β * hb.kappa') = formNorm β * (lam ^ (d - 1) * hb.kappa')
    ring
  have hform : formNorm (Q.sepForm ψ) ≤ (1 + (1 / 2 : ℝ) ^ n) * formNorm β := by
    have h := Q.sepForm_formNorm_le hP2 ψ hΨ
    rw [← hβψ, hχ] at h
    have h1 : (Q.Dg : ℝ) * (Q.sepΛ * (formNorm β * χ) / (Q.u ^ 2 * Q.ρ ^ (Q.P - Q.d + 1))) ≤
        formNorm β * ((1 / 2 : ℝ) ^ n / 2) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hPform hN0)
      have : (Q.Dg : ℝ) = (d : ℝ) * (P : ℝ) := by
        show ((d * P : ℕ) : ℝ) = _
        push_cast; ring
      rw [this]
      show (d : ℝ) * P * (Λ * (formNorm β * χ) / (u ^ 2 * ρ ^ (P - d + 1))) = _
      ring
    have h2 : Q.ε * (Q.u ^ 3 + 1) * ((Q.Dg : ℝ) * (Q.sepΛ ^ 2 * (formNorm β * χ))) ≤
        formNorm β * ((1 / 2 : ℝ) ^ n / 2) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hεform hN0)
      show ε * (u ^ 3 + 1) * (((d * P : ℕ) : ℝ) * (Λ ^ 2 * (formNorm β * χ))) = _
      ring
    linarith
  refine ⟨Q, 2 * θ / lam, if n % 3 = 0 then min μb μ else μb, Q.sepForm ψ, hNd, hθ'0, hθ'1, ?_,
    Q.sepForm_isBalanced ψ, Q.norm_h00 he, ?_, ⟨?_⟩⟩
  · split_ifs
    · exact lt_min hμb hμ0
    · exact hμb
  · intro h1
    rw [ite_eq_right (by omega)]
    exact hbud2
  exact
    { V := Q.Vli
      Wp := Q.Wp
      Wm := Q.Wm
      η := η
      ν := (1 / 2 : ℝ) ^ (n + 3) * μb
      μ := μ
      c := 0
      η_pos := hη0
      η_le := hηm
      ν_pos := hε₁
      μ_pos := hμ0
      ν_le := le_rfl
      μb_le := by
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      μb_le_μ := fun h => by rw [ite_eq_left h]; exact min_le_right _ _
      H1_fwd := fun p hp => (H1_of_comparison Q.Vli Q.D_comp_V.1 Q.D_comp_V.2 (hLP.2 p hp).1).1
      H1_adj := fun p hp => (H1_of_comparison Q.Vli Q.D_comp_V.1 Q.D_comp_V.2 (hLP.2 p hp).1).2
      H1_norm := fun p hp => (hLP.2 p hp).2.1
      H2_mono := le_trans (by omega) h3d
      H2_sep := fun _ => h3d
      H3_Wp := fun v => (Q.W_V v).1
      H3_Wm := fun v => (Q.W_V v).2
      H3_bessel := Q.W_bessel
      H4 := fun pp pm hpp hpm => by
        obtain ⟨g, h1, h2, h3, h4, h5⟩ := Q.split hτ0 hτ1 hη0 hη1 hρd hB1 hBt hu₁' hu₂ (P0 := P)
          hM0 le_rfl hθ0 hpp hpm
        refine ⟨g, ⟨h1, h2, h3, h4⟩, ?_⟩
        rw [Q.half_sum_W]
        exact h5.trans hbud
      H5 := fun _ v w hv hw h1 h2 => by
        obtain ⟨g, g1, g2, g3, g4, g5⟩ := hμ v w hv hw h1 h2
        exact ⟨g, ⟨g1, g2, g3, g4⟩, g5⟩
      one_le_c := fun h => absurd h hn
      c_le := fun h => absurd h hn
      H6_fwd := fun h => absurd h hn
      H6_adj := fun h => absurd h hn
      H6_norm := fun h => absurd h hn
      form_sep := fun _ x y => by
        rw [hβψ]; exact (Q.exactCompat hP2 ψ x y).2.2.2.1
      form_conv := fun h => absurd h hn
      form_norm := hform }

end InvSubset
