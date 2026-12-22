import InvSubset.Dynamics.Criterion

/-!
# Dynamics: balanced forms and cyclicity of `T ⊕ T`; strong hypercyclicity

Paper labels: `thm:main` (Theorem 1.1), `lem:balanced` (Lemma 2.2), `sec:intro` (Section 1),
 `sec:forms` (Section 2).

Paper (`inverse_hyp.tex`), Section 2:

> **Lemma 2.2.** Let `X` be a Hausdorff topological vector space, let `T` be an operator on `X`, and
> let `β ≠ 0` be a continuous bilinear form on `X` which is balanced for `T`.
> (a) `T ⊕ T` has no cyclic vector; in particular it is not hypercyclic.
> (b) `T ⊕ T` is not topologically transitive, that is, `T` is not weakly mixing.
> (c) If `T` is invertible, then `β` is also balanced for `T⁻¹`.

(b) is `not_weaklyMixing_of_balanced` in `InvSubset/Dynamics/Criterion.lean`. Here:
* `not_isCyclic_prodMap_of_balanced` — Lemma 2.2(a);
* `IsBalanced.symm` — Lemma 2.2(c), for `T` a `ContinuousLinearEquiv`.

Paper, Section 1, "Strongly hypercyclic operators":

> An invertible operator `A` is strongly hypercyclic if and only if every nonzero vector is
> hypercyclic for `A⁻¹` [Ansari, Khani-Robati, Hedayatian 2018, Proposition 6].

* `isStronglyHypercyclic_iff` — this equivalence, proved here. The end of the proof of Theorem 1.1
  uses one direction, for `R⁻¹`: "By (ii) there is `n ≥ 0` with `Rⁿx ∈ U`, that is, `x ∈ (R⁻¹)ⁿ(U)`."

The proof of (a) is the paper's: the functionals `(a, c) ↦ β(a, y) − β(x, c)` and, for each `b`,
`(a, c) ↦ β(a, b)` vanish on the orbit of a cyclic vector `(x, y)`, hence everywhere.
Deviations (see `DEVIATIONS.md`, R2, R3): Hausdorffness is not assumed.
-/

open Filter Topology

namespace InvSubset

section General

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

theorem prodMap_iterate_apply (T : X →L[ℂ] X) (n : ℕ) (v : X × X) :
    (⇑(T.prodMap T))^[n] v = ((⇑T)^[n] v.1, (⇑T)^[n] v.2) := by
  have : (⇑(T.prodMap T)) = Prod.map ⇑T ⇑T := rfl
  rw [this, Prod.map_iterate]
  rfl

/-- A continuous linear functional on `X × X` that vanishes on the orbit of a cyclic vector
of `T ⊕ T` vanishes identically. -/
theorem eq_zero_of_isCyclic_prodMap {T : X →L[ℂ] X} {v : X × X}
    (hv : IsCyclic (T.prodMap T) v) (f : X × X →ₗ[ℂ] ℂ) (hf : Continuous f)
    (horb : ∀ n : ℕ, f ((⇑T)^[n] v.1, (⇑T)^[n] v.2) = 0) (z : X × X) : f z = 0 := by
  have hspan : Submodule.span ℂ (Set.range fun n : ℕ => (⇑(T.prodMap T))^[n] v) ≤
      LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, prodMap_iterate_apply]
    exact horb n
  have hclosed : IsClosed ((LinearMap.ker f : Submodule ℂ (X × X)) : Set (X × X)) := by
    have : ((LinearMap.ker f : Submodule ℂ (X × X)) : Set (X × X)) = f ⁻¹' {0} := by
      ext; simp
    rw [this]
    exact isClosed_singleton.preimage hf
  have hz : z ∈ closure (Submodule.span ℂ (Set.range fun n : ℕ => (⇑(T.prodMap T))^[n] v) :
      Set (X × X)) := hv z
  have := closure_minimal (fun x hx => hspan hx) hclosed hz
  simpa using this

/-- **Paper Lemma 2.2(a).** If `β ≠ 0` is a (jointly) continuous bilinear form balanced for `T`,
then `T ⊕ T` has no cyclic vector. -/
theorem not_isCyclic_prodMap_of_balanced (T : X →L[ℂ] X) (β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hcont : Continuous fun p : X × X => β p.1 p.2) (hβ0 : β ≠ 0) (hβ : IsBalanced β T)
    (v : X × X) : ¬ IsCyclic (T.prodMap T) v := by
  intro hv
  obtain ⟨x, y⟩ := v
  have hcl : ∀ b : X, Continuous fun a : X => β a b := fun b =>
    hcont.comp (continuous_id.prodMk continuous_const)
  have hcr : ∀ a : X, Continuous fun b : X => β a b := fun a =>
    hcont.comp (continuous_const.prodMk continuous_id)
  -- Λ(a, b) = β(a, y) - β(x, b) vanishes on the orbit, hence everywhere; so β(x, ·) = 0
  have hx : ∀ b : X, β x b = 0 := by
    intro b
    let Λ : X × X →ₗ[ℂ] ℂ :=
      (β.flip y).comp (LinearMap.fst ℂ X X) - (β x).comp (LinearMap.snd ℂ X X)
    have hΛc : Continuous Λ :=
      ((hcl y).comp continuous_fst).sub ((hcr x).comp continuous_snd)
    have h := eq_zero_of_isCyclic_prodMap hv Λ hΛc (fun n => by
      simp [Λ, hβ.iterate]) (0, b)
    simpa [Λ] using h
  -- for each b, (a, c) ↦ β(a, b) vanishes on the orbit, since β(Tⁿx, b) = β(x, Tⁿb) = 0
  apply hβ0
  ext a b
  let Φ : X × X →ₗ[ℂ] ℂ := (β.flip b).comp (LinearMap.fst ℂ X X)
  have hΦc : Continuous Φ := (hcl b).comp continuous_fst
  have h := eq_zero_of_isCyclic_prodMap hv Φ hΦc (fun n => by
    simp [Φ, hβ.iterate, hx]) (a, 0)
  simpa [Φ] using h

/-- **Paper Lemma 2.2(c).** A form balanced for an invertible `R` is balanced for `R⁻¹`. -/
theorem IsBalanced.symm {β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ} {R : X ≃L[ℂ] X}
    (hβ : IsBalanced β (R : X →L[ℂ] X)) : IsBalanced β (R.symm : X →L[ℂ] X) := by
  intro x y
  have h := hβ (R.symm x) (R.symm y)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  simpa using h.symm

/-- The iterates of `R` and `R⁻¹` are inverse to each other. -/
theorem ContinuousLinearEquiv.iterate_symm_apply (R : X ≃L[ℂ] X) (n : ℕ) (x : X) :
    (⇑R)^[n] ((⇑R.symm)^[n] x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    simp

theorem ContinuousLinearEquiv.symm_iterate_apply (R : X ≃L[ℂ] X) (n : ℕ) (x : X) :
    (⇑R.symm)^[n] ((⇑R)^[n] x) = x := by
  simpa using ContinuousLinearEquiv.iterate_symm_apply R.symm n x

/-- **Paper §1** ([Ansari, Khani-Robati, Hedayatian 2018, Prop. 6]): an invertible `R` is strongly hypercyclic if and only if every
nonzero vector is hypercyclic for `R⁻¹`. -/
theorem isStronglyHypercyclic_iff (R : X ≃L[ℂ] X) :
    IsStronglyHypercyclic (R : X →L[ℂ] X) ↔
      ∀ x : X, x ≠ 0 → IsHypercyclic (R.symm : X →L[ℂ] X) x := by
  constructor
  · intro h x hx
    rw [IsHypercyclic, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h U hU hUne hx)
    obtain ⟨u, huU, rfl⟩ := hn
    refine ⟨u, huU, n, ?_⟩
    simpa using ContinuousLinearEquiv.symm_iterate_apply R n u
  · intro h U hU hUne x hx
    obtain ⟨z, hzU, n, rfl⟩ := dense_iff_inter_open.1 (h x hx) U hU hUne
    refine Set.mem_iUnion.2 ⟨n, (⇑R.symm)^[n] x, by simpa using hzU, ?_⟩
    simpa using ContinuousLinearEquiv.iterate_symm_apply R n x

end General

end InvSubset
