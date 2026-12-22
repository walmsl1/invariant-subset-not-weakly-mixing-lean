/-
StatementAppendix.lean — trusted statement file for Appendix A of `inverse_hyp.tex`, "The operators of
[BCNR] are weakly mixing". It imports `Statement` alone, and `Statement` imports Mathlib alone. Numbers and
letters are those of the paper.

Paper labels: `app:bcnr` (Appendix A), `cor:bw-HC` (Corollary A.2), `def:multigroup` (Definition 4.3),
`eq:gadget` (4.13), `eq:mg-u` (4.14), `lem:multigroup` (Lemma 4.4), `def:tower` (Definition 3.3),
`thm:towers` (Theorem 3.5), `eq:tests` (3.1), `eq:tw-iota` (3.2), `subsec:limit` (Section 3.3),
"Hankel forms on blocks" (Section 2.1), `thm:main` (Theorem 1.1).

It contains
  part 1  blocks (Section 2.1), tests (3.1), towers with (H1)–(H5) (Definition 3.3) and the embeddings (3.2),
  part 2  the grid of Definition 4.3, as a property of a block (`GroupGrid`),
  part 3  the hypotheses (B1) and (B2) of Appendix A on a tower (`SepLevel`, `IsBCNRTower`),
  part 4  the statement of Corollary A.2 (`AppendixA`).
[BCNR] is Badea, Calderaro, Noor and Reis, arXiv:2612.17942v1.

`Statement.lean` does not import this file, so nothing here has to be read in order to know what Theorem 1.1
says. The proof of Theorem 1.1 uses the definitions of part 1, and those of parts 2 to 4 it does not use.
-/
import Statement

open Polynomial Filter Topology Module
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ## Part 1. Blocks, tests and towers -/

/-- The coefficient norm `|p|₁ = Σ_j |p_j|`. -/
def l1 (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖

section Blocks

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Section 2.1: `(K, t, e)` is a *block of dimension `d`*: `d ≥ 1`, `dim K = d`, `t^d = 0`,
and `e, te, …, t^{d-1}e` span `K` (hence form a basis). The paper's normalization `‖e‖ = 1` is not
part of this predicate; it is the field `HTower.e_norm` below. -/
def IsBlock (t : K →L[ℂ] K) (e : K) (d : ℕ) : Prop :=
  1 ≤ d ∧ finrank ℂ K = d ∧ t ^ d = 0 ∧
    Submodule.span ℂ (Set.range fun i : Fin d => (t ^ (i : ℕ)) e) = ⊤

/-- (3.1): the *tests* `𝒯_θ(K, t) = {p ∈ z²ℂ[z] : deg p < d, |p|₁ ≤ θ, ‖p(t)‖ ≤ 1}`. (Since
`d ≥ 1`, the zero polynomial is a test, as in the paper, where its degree is `−∞`.) -/
def Tests (t : K →L[ℂ] K) (d : ℕ) (θ : ℝ) : Set ℂ[X] :=
  {p | X ^ 2 ∣ p ∧ p.natDegree < d ∧ l1 p ≤ θ ∧ ‖aeval t p‖ ≤ 1}

end Blocks

/-- The standard unit vector `b_j` of `ℓ²` (indexed from `0`; the paper's `b_{j+1}`). -/
def unitVec (j : ℕ) : L2 := lp.single 2 j (1 : ℂ)

/-- **Paper Definition 3.3 (tower), with (H1)–(H5) and without (H6).** This is what Appendix A calls a
tower: the data of Definition 3.3 without `q_n` and `c_n`, with (H1)–(H5) only. The paper's proofs of
Theorem 3.5(a), (b) use no more. Leaving out (H6) does not enlarge the class of towers: by (H1) and (H5),
every `HTower` satisfies (H6) with `q_n = f`, `c_n = 1` (`HTower.exists_H6` in `InvSubset/Sanity.lean`).

Indexing: `V n = V_n : K_n → K_{n+1}`, `Wp n = W_n⁺`, `Wm n = W_n⁻`; the sequences `η, ν` are used at
indices `n + 1`, and `μ` at `n + 1` with `n ≡ 0 (mod 3)`. -/
structure HTower where
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  d : ℕ → ℕ
  T : ∀ n, K n →L[ℂ] K n
  e : ∀ n, K n
  /-- `(K_n, T_n, e_n)` is a block of dimension `d_n` … -/
  isBlock : ∀ n, IsBlock (T n) (e n) (d n)
  /-- … with a unit cyclic vector (Section 2.1) -/
  e_norm : ∀ n, ‖e n‖ = 1
  /-- `(K₀, T₀, e₀) = (ℂ, 0, 1)`, up to an isometry -/
  d_zero : d 0 = 1
  T_zero : T 0 = 0
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  Wp : ∀ n, K (n + 1) →L[ℂ] K n
  Wm : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  η : ℕ → ℝ
  θ : ℕ → ℝ
  ν : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  τ_le_one : ∀ n, τ n ≤ 1
  τ_anti : Antitone τ
  η_pos : ∀ n, 0 < η (n + 1)
  η_le : ∀ n, η (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1)
  θ_pos : ∀ n, 0 < θ n
  θ_le_one : ∀ n, θ n ≤ 1
  ν_pos : ∀ n, 0 < ν (n + 1)
  μ_pos : ∀ n, n % 3 = 0 → 0 < μ (n + 1)
  /-- (H1), first line, first norm: `‖p(T_{n+1})V_n − V_n p(T_n)‖ ≤ η_{n+1}|p|₁` for `deg p ≤ d_n` -/
  H1_fwd : ∀ n (p : ℂ[X]), p.natDegree ≤ d n →
    ‖aeval (T (n + 1)) p ∘L (V n).toContinuousLinearMap -
        (V n).toContinuousLinearMap ∘L aeval (T n) p‖ ≤ η (n + 1) * l1 p
  /-- (H1), first line, second norm: `‖p(T_{n+1})*V_n − V_n p(T_n)*‖ ≤ η_{n+1}|p|₁` -/
  H1_adj : ∀ n (p : ℂ[X]), p.natDegree ≤ d n →
    ‖ContinuousLinearMap.adjoint (aeval (T (n + 1)) p) ∘L (V n).toContinuousLinearMap -
        (V n).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (aeval (T n) p)‖ ≤
      η (n + 1) * l1 p
  /-- (H1), second line: `‖p(T_{n+1})‖ ≤ max{‖p(T_n)‖, (1+τ_n)|p|₁} + η_{n+1}|p|₁` -/
  H1_norm : ∀ n (p : ℂ[X]), p.natDegree ≤ d n →
    ‖aeval (T (n + 1)) p‖ ≤ max ‖aeval (T n) p‖ ((1 + τ n) * l1 p) + η (n + 1) * l1 p
  /-- (H2): `d_{n+1} ≥ d_n`, and `d_n → ∞` -/
  H2_mono : ∀ n, d n ≤ d (n + 1)
  H2_tendsto : Tendsto d atTop atTop
  /-- (H3): `W_n^± V_n = I`, and `½(‖W_n⁺v‖² + ‖W_n⁻v‖²) ≤ ‖v‖²` -/
  H3_Wp : ∀ n (v : K n), Wp n (V n v) = v
  H3_Wm : ∀ n (v : K n), Wm n (V n v) = v
  H3_bessel : ∀ n (v : K (n + 1)), (‖Wp n v‖ ^ 2 + ‖Wm n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- (H4): for all `p₊, p₋ ∈ 𝒯_n` there is `g ∈ 𝒯_{n+1}` with
  `‖g(T_{n+1}) − ½ Σ_± (W_n^±)* p_±(T_n) W_n^±‖ ≤ ν_{n+1}` -/
  H4 : ∀ n (pp pm : ℂ[X]), pp ∈ Tests (T n) (d n) (θ n) → pm ∈ Tests (T n) (d n) (θ n) →
    ∃ g ∈ Tests (T (n + 1)) (d (n + 1)) (θ (n + 1)),
      ‖aeval (T (n + 1)) g - (1 / 2 : ℂ) •
          (ContinuousLinearMap.adjoint (Wp n) ∘L aeval (T n) pp ∘L Wp n +
            ContinuousLinearMap.adjoint (Wm n) ∘L aeval (T n) pm ∘L Wm n)‖ ≤ ν (n + 1)
  /-- (H4), second sentence, as partial sums: `Σ_{j ≥ n₀+2} ν_j ≤ μ_{n₀+1}/4` for `n₀ ≡ 0 (mod 3)` -/
  H4_tail : ∀ n₀, n₀ % 3 = 0 → ∀ N, ∑ j ∈ Finset.Ico (n₀ + 2) N, ν j ≤ μ (n₀ + 1) / 4
  /-- (H5): if `n ≡ 0 (mod 3)`, `‖v‖, ‖w‖ ≤ 2` and `‖W_n⁻v‖, ‖W_n⁺w‖ ≥ ½`, there is `g ∈ 𝒯_{n+1}` with
  `Re⟨g(T_{n+1})v, w⟩ ≥ μ_{n+1}`. (The paper's inner product is linear in the first variable,
  Mathlib's in the second.) -/
  H5 : ∀ n, n % 3 = 0 → ∀ v w : K (n + 1), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Wm n v‖ →
    1 / 2 ≤ ‖Wp n w‖ → ∃ g ∈ Tests (T (n + 1)) (d (n + 1)) (θ (n + 1)),
      μ (n + 1) ≤ (⟪w, aeval (T (n + 1)) g v⟫_ℂ).re

attribute [instance] HTower.nacg HTower.ips HTower.fd

/-- Section 3.3, (3.2): isometries `ι_n : K_n → ℓ²` with `ι_{n+1} V_n = ι_n` and
`ι_n K_n = span{b_1, …, b_{d_n}}`. -/
def IsTowerEmbedding (𝔗 : HTower) (ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2) : Prop :=
  (∀ n (v : 𝔗.K n), ι (n + 1) (𝔗.V n v) = ι n v) ∧
    ∀ n, LinearMap.range (ι n).toLinearMap =
      Submodule.span ℂ (Set.range fun j : Fin (𝔗.d n) => unitVec j)

/-! ## Part 2. Grids -/

section Grids

variable {K E : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The chain vector `h_{r,i} = S^{rP+i} x` of a block `(E, S, x)`, for rows of length `P`. -/
def chainVec (S : E →L[ℂ] E) (x : E) (P r i : ℕ) : E := (S ^ (r * P + i)) x

/-- The coordinate `φ_{r,i}`, as a function on `ℕ × ℕ` which is `0` out of range. -/
def coordVec {R P : ℕ} (φ : OrthonormalBasis (Fin R × Fin P) ℂ E) (r i : ℕ) : E :=
  if h : r < R ∧ i < P then φ (⟨r, h.1⟩, ⟨i, h.2⟩) else 0

/-- **Paper Definition 4.3**, read as a property: `(E, S, x)` is the block of a grid over `(K, t, e)` with
`G` groups of `d` rows of length `P`. Group `g` has first row `gd`, coefficient `c g`, copy scale `s g`,
head scale `Γ g` and gap scale `γ g`, and `ρ` is the weight of the gaps. The paper defines the chain
vectors `h_{r,i}` by (4.13) and then `S` by `S h_k = h_{k+1}`; here `h_k = S^k x`, and (4.13) is required.
`copy`, `recur`, `gap` are the three lines of (4.13). -/
structure GroupGrid (G : ℕ) (t : K →L[ℂ] K) (e : K) (d : ℕ) (S : E →L[ℂ] E) (x : E) (P : ℕ)
    (ρ : ℝ) (c s Γ γ : Fin G → ℝ) where
  /-- the coordinates `φ_{r,i}`, `0 ≤ r < Gd`, `0 ≤ i < P` -/
  φ : OrthonormalBasis (Fin (G * d) × Fin P) ℂ E
  /-- the isometries `J_g` of the copy heads … -/
  J : Fin G → K →ₗᵢ[ℂ] E
  /-- … onto the span of the head coordinates of row `gd` -/
  range_J : ∀ g : Fin G, LinearMap.range (J g).toLinearMap =
    Submodule.span ℂ (Set.range fun i : Fin d => coordVec φ (g * d) i)
  copy : ∀ (g : Fin G) (i : ℕ), i < d →
    chainVec S x P (g * d) i = ((s g : ℝ) : ℂ) • J g ((t ^ i) e)
  recur : ∀ (g : Fin G) (j i : ℕ), 1 ≤ j → i + j < d →
    chainVec S x P (g * d + j) i =
      ((c g : ℝ) : ℂ) • chainVec S x P (g * d + j - 1) (i + 1) +
        ((Γ g : ℝ) : ℂ) • coordVec φ (g * d + j) i
  gap : ∀ (g : Fin G) (j i : ℕ), j < d → d ≤ i + j → i < P →
    chainVec S x P (g * d + j) i = ((γ g * ρ ^ i : ℝ) : ℂ) • coordVec φ (g * d + j) i
  /-- the chain ends after the last group -/
  pow_last : (S ^ (G * d * P)) x = 0

end Grids

/-! ## Part 3. The hypotheses (B1) and (B2) -/

/-- **(B1) at the level `n`** (used for `n ≡ 0, 1 (mod 3)`): the step from level `n` to level `n+1` is a
separation step of [BCNR], that is, the two-group grid with `c_∓ = ∓λ` and the scales
`s = 1, u³`, `Γ = u, u⁴`, `γ = u², u⁵`, and `V_n = (J_− + J_+)/√2`. The groups `0, 1` are the paper's `−, +`.

The paper asks for (4.14) with `G = 2`. The fields `small` and `long` are weaker: they have `κ` in place of
`C_1 ≥ κ` and `1` in place of `M_0 ≥ 1`, and the condition on `C_2` is left out. So the class of towers here
contains that of the paper. -/
structure SepLevel (𝔗 : HTower) (n : ℕ) where
  /-- `λ_n` -/
  lam : ℝ
  /-- `u_n` -/
  u : ℝ
  /-- the row length `P^{(n)}` -/
  P : ℕ
  two_le_lam : 2 ≤ lam
  u_pos : 0 < u
  u_lt_one : u < 1
  P_ge : 𝔗.d n + 2 ≤ P
  grid : GroupGrid 2 (𝔗.T n) (𝔗.e n) (𝔗.d n) (𝔗.T (n + 1)) (𝔗.e (n + 1)) P
    ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ![-lam, lam] ![1, u ^ 3] ![u, u ^ 4] ![u ^ 2, u ^ 5]
  V_eq : ∀ v : 𝔗.K n, 𝔗.V n v = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (grid.J 0 v + grid.J 1 v)
  /-- the coordinate functionals `ξ_i` of the basis `T_n^i e_n` (unique, by `ξ_apply`) -/
  ξ : Fin (𝔗.d n) → (𝔗.K n →L[ℂ] ℂ)
  ξ_apply : ∀ i j : Fin (𝔗.d n), ξ i ((𝔗.T n ^ (j : ℕ)) (𝔗.e n)) = if i = j then 1 else 0
  /-- the bound `B_n = max{1+τ_n, max_{k<d_n} ‖T_n^k‖}`; any upper bound may be used -/
  B : ℝ
  B_ge : 1 + 𝔗.τ n ≤ B
  norm_pow_le : ∀ k < 𝔗.d n, ‖𝔗.T n ^ k‖ ≤ B
  /-- `(4d−1) κ u ≤ η_{n+1} / (2(d+1)B²)`, where `κ = Σ_i ‖ξ_i‖` -/
  small : (4 * (𝔗.d n : ℝ) - 1) * (∑ i, ‖ξ i‖) * u ≤ 𝔗.η (n + 1) / (2 * ((𝔗.d n : ℝ) + 1) * B ^ 2)
  /-- `1 ≤ u⁶ ρ^{P−1}` -/
  long : 1 ≤ u ^ 6 * ((1 + 𝔗.τ n) ^ ((𝔗.d n : ℝ)⁻¹)) ^ (P - 1)

/-- **The towers of Appendix A**: towers with (H1)–(H5), (B1) and (B2). For `n ≡ 2 (mod 3)`, (B2) says that
`e_{n+1} = V_n e_n` and `T_{n+1}^i V_n e_n = V_n T_n^i e_n` for `0 ≤ i < d_n`. The towers of
[BCNR, Section 5.b] have these properties; that is a statement about the preprint, checked by reading,
and not part of the formalization. -/
def IsBCNRTower (𝔗 : HTower) : Prop :=
  (∀ n, n % 3 ≠ 2 → Nonempty (SepLevel 𝔗 n)) ∧
    ∀ n, n % 3 = 2 → 𝔗.e (n + 1) = 𝔗.V n (𝔗.e n) ∧
      ∀ i < 𝔗.d n, (𝔗.T (n + 1) ^ i) (𝔗.V n (𝔗.e n)) = 𝔗.V n ((𝔗.T n ^ i) (𝔗.e n))

/-! ## Part 4. The statement of Corollary A.2 -/

/-- **Corollary A.2**, without its last sentence. Let `T` be the limit operator of a tower with (B1) and
(B2), and suppose that `T` is hypercyclic. Then `T` satisfies the Hypercyclicity Criterion, and `T ⊕ T` is
hypercyclic. The limit operator is given here as any `T ∈ B(ℓ²)` with `ι_n T_n ι_n^* → T`
strongly; such a `T` is unique, and it exists by Theorem 3.5(a). -/
def AppendixA : Prop :=
  ∀ 𝔗 : HTower, IsBCNRTower 𝔗 → ∀ ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2, IsTowerEmbedding 𝔗 ι →
    ∀ T : L2 →L[ℂ] L2,
      (∀ x : L2, Tendsto
        (fun n => ι n (𝔗.T n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)))
        atTop (𝓝 (T x))) →
      (∃ x : L2, IsHypercyclic T x) →
        SatisfiesHC T ∧ ∃ v : L2 × L2, IsHypercyclic (T.prodMap T) v

end InvSubset
