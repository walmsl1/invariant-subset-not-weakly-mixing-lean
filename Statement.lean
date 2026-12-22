/-
Statement.lean — trusted statement file for the Lean verification of
  "An invertible Hilbert space counterexample to the invariant subset problem which is not weakly mixing"
  (`inverse_hyp.tex`), called "the paper" below. Numbers and letters are those of the paper.

Paper labels: `thm:main` (Theorem 1.1), `sec:intro` (Section 1), `sec:forms` (Section 2),
`def:balanced` (Definition 2.1), `subsec:proofmain` (Section 7.2).

Imports Mathlib only. It contains
  part 1  the vocabulary: linear dynamics (Sections 1 and 2) and `ℓ²`,
  part 2  the statement of Theorem 1.1 (`MainTheorem`).
Every definition in this file is used in `MainTheorem`. The theorem is proved in `Solution.lean`
(`Solution.mainTheorem`). No `axiom` is declared anywhere in the project, so
`#print axioms Solution.mainTheorem` must show only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Filter Topology

noncomputable section

namespace InvSubset

/-! ## Part 1. Vocabulary -/

section Dynamics

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- `x` is *hypercyclic* for `T`: the orbit `{Tⁿx : n ≥ 0}` is dense. -/
def IsHypercyclic (T : X →L[ℂ] X) (x : X) : Prop :=
  Dense (Set.range fun n : ℕ => (⇑T)^[n] x)

/-- `x` is *cyclic* for `T`: the linear span of the orbit is dense. -/
def IsCyclic (T : X →L[ℂ] X) (x : X) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) : Set X)

/-- Topological transitivity of a self-map. -/
def IsTopTransitive {Y : Type*} [TopologicalSpace Y] (f : Y → Y) : Prop :=
  ∀ U V : Set Y, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ n : ℕ, (f^[n] '' U ∩ V).Nonempty

/-- Section 1: `T` is *weakly mixing* if `T ⊕ T` is topologically transitive on `X ⊕ X`. The paper recalls
there that on a separable Banach space this holds if and only if `T ⊕ T` is hypercyclic; for `ℓ²` this is
`isWeaklyMixing_L2_iff` in `InvSubset/Sanity.lean`. -/
def IsWeaklyMixing (T : X →L[ℂ] X) : Prop :=
  IsTopTransitive (Prod.map ⇑T ⇑T)

/-- The Hypercyclicity Criterion, in the form of Bès–Peris, as in Grosse-Erdmann–Peris, *Linear
Chaos*: an increasing sequence `(n_k)`, dense sets `X₀, Y₀` and maps `S_k : Y₀ → X` with
`T^{n_k} x → 0` on `X₀`, `S_k y → 0` and `T^{n_k} S_k y → y` on `Y₀`. (Maps `S k` are arbitrary
functions; only their values on `Y₀` matter. The paper names the criterion and does not restate it.) -/
def SatisfiesHC (T : X →L[ℂ] X) : Prop :=
  ∃ (n : ℕ → ℕ) (X₀ Y₀ : Set X) (S : ℕ → X → X),
    StrictMono n ∧ Dense X₀ ∧ Dense Y₀ ∧
    (∀ x ∈ X₀, Tendsto (fun k => (⇑T)^[n k] x) atTop (𝓝 0)) ∧
    (∀ y ∈ Y₀, Tendsto (fun k => S k y) atTop (𝓝 0)) ∧
    (∀ y ∈ Y₀, Tendsto (fun k => (⇑T)^[n k] (S k y)) atTop (𝓝 y))

/-- Section 1: `R` is *strongly hypercyclic* if `X ∖ {0} ⊆ ⋃ₙ Rⁿ(U)` for every nonempty open `U`. -/
def IsStronglyHypercyclic (R : X →L[ℂ] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → {x : X | x ≠ 0} ⊆ ⋃ n : ℕ, (⇑R)^[n] '' U

/-- Paper Definition 2.1: a bilinear form `β` is *balanced* for `T` if `β(Tx, y) = β(x, Ty)`. (The
paper's definition includes continuity of `β`; here continuity or boundedness is stated separately.) -/
def IsBalanced (β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ) (T : X →L[ℂ] X) : Prop :=
  ∀ x y : X, β (T x) y = β x (T y)

end Dynamics

/-- `ℓ²(ℕ, ℂ)`. -/
abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

/-! ## Part 2. The statement of the main theorem -/

/-- **Theorem 1.1.** Let `0 < α < 1/2`. There is a bounded operator `T` on `ℓ²` with `‖T‖ ≤ 3` such that the
operator `R = (1−α)I + αT` has the following properties.
(i) `R` is invertible.
(ii) Every nonzero vector of `ℓ²` is hypercyclic for `R` and for `R*`.
(iii) There is a bounded bilinear form `β ≠ 0` on `ℓ²` such that `β(Rx, y) = β(x, Ry)` for all
`x, y ∈ ℓ²`.
Consequently `R ⊕ R` has no cyclic vector, neither `R` nor `R⁻¹` is weakly mixing or satisfies the
Hypercyclicity Criterion, and `R⁻¹` is strongly hypercyclic.

"Invertible" is stated by taking `R` to be a continuous linear equivalence whose underlying operator
is `(1−α)I + αT`; `R⁻¹` is `R.symm`.

The statement below also has `‖T‖ < (1−α)/α`. The theorem in the paper does not list this bound; its proof
(Section 7.2) shows it and uses it for (i). So `MainTheorem` is Theorem 1.1 with one more conclusion. -/
def MainTheorem : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ T : L2 →L[ℂ] L2,
    ‖T‖ ≤ 3 ∧ ‖T‖ < (1 - α) / α ∧
    ∃ R : L2 ≃L[ℂ] L2,
      (R : L2 →L[ℂ] L2) = ((1 - α : ℝ) : ℂ) • (1 : L2 →L[ℂ] L2) + ((α : ℝ) : ℂ) • T ∧
      (∀ x : L2, x ≠ 0 → IsHypercyclic (R : L2 →L[ℂ] L2) x ∧
        IsHypercyclic (ContinuousLinearMap.adjoint (R : L2 →L[ℂ] L2)) x) ∧
      (∃ β : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ, β ≠ 0 ∧ (∃ C : ℝ, ∀ x y, ‖β x y‖ ≤ C * ‖x‖ * ‖y‖) ∧
        IsBalanced β (R : L2 →L[ℂ] L2)) ∧
      (∀ v : L2 × L2, ¬ IsCyclic ((R : L2 →L[ℂ] L2).prodMap (R : L2 →L[ℂ] L2)) v) ∧
      ¬ IsWeaklyMixing (R : L2 →L[ℂ] L2) ∧ ¬ SatisfiesHC (R : L2 →L[ℂ] L2) ∧
      ¬ IsWeaklyMixing (R.symm : L2 →L[ℂ] L2) ∧ ¬ SatisfiesHC (R.symm : L2 →L[ℂ] L2) ∧
      IsStronglyHypercyclic (R.symm : L2 →L[ℂ] L2)

end InvSubset
