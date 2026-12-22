import Statement

/-!
# Dynamics: the Hypercyclicity Criterion and balanced forms (paper Lemma 2.2(b))

Paper labels: `def:balanced` (Definition 2.1), `lem:balanced` (Lemma 2.2), `sec:forms` (Section 2).

Paper (`inverse_hyp.tex`), Section 2:

> **Definition 2.1.** Let `T` be an operator on `X`. A continuous bilinear form `β` on `X` is
> *balanced for `T`* if `β(Tx, y) = β(x, Ty)` for all `x, y ∈ X`. Then `β(p(T)x, y) = β(x, p(T)y)`
> for every polynomial `p`.
>
> **Lemma 2.2.** Let `X` be a Hausdorff topological vector space, let `T` be an operator on `X`, and
> let `β ≠ 0` be a continuous bilinear form on `X` which is balanced for `T`. […]
> (b) `T ⊕ T` is not topologically transitive, that is, `T` is not weakly mixing.

* `weaklyMixing_of_HC`: the Hypercyclicity Criterion implies weak mixing (`T ⊕ T` topologically
  transitive) — the easy direction, with no Baire category argument and no Bès–Peris theorem.
* `IsBalanced.iterate`: `β(Tⁿx, y) = β(x, Tⁿy)`, the case `p = zⁿ` of the last sentence of
  Definition 2.1.
* `not_weaklyMixing_of_balanced`: Lemma 2.2(b) — a nonzero jointly continuous bilinear form
  balanced for `T` rules out weak mixing (any Hausdorff TVS; here any TVS).
* `not_HC_of_balanced`: together, `T` fails the Hypercyclicity Criterion.

Deviations (see `DEVIATIONS.md`, S3, R1): the paper derives "does not satisfy the Hypercyclicity
Criterion" from [Bès–Peris 1999, Theorem 2.3]; here it follows from `weaklyMixing_of_HC`.
-/

open Filter Topology

namespace InvSubset

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X]

theorem iterate_eq_pow (T : X →L[ℂ] X) (n : ℕ) : (⇑T)^[n] = ⇑(T ^ n) :=
  (FunLike.coe_pow_eq_iterate T n).symm

/-- The Hypercyclicity Criterion implies weak mixing. -/
theorem weaklyMixing_of_HC (T : X →L[ℂ] X) (h : SatisfiesHC T) : IsWeaklyMixing T := by
  obtain ⟨n, X₀, Y₀, S, -, hX₀, hY₀, hTx, hS, hTS⟩ := h
  intro U V hU hV ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, ha₁, ha₂, hUU⟩ := isOpen_prod_iff.1 hU a₁ a₂ ha
  obtain ⟨V₁, V₂, hV₁, hV₂, hb₁, hb₂, hVV⟩ := isOpen_prod_iff.1 hV b₁ b₂ hb
  obtain ⟨x₁, hx₁U, hx₁⟩ := hX₀.inter_open_nonempty U₁ hU₁ ⟨a₁, ha₁⟩
  obtain ⟨x₂, hx₂U, hx₂⟩ := hX₀.inter_open_nonempty U₂ hU₂ ⟨a₂, ha₂⟩
  obtain ⟨y₁, hy₁V, hy₁⟩ := hY₀.inter_open_nonempty V₁ hV₁ ⟨b₁, hb₁⟩
  obtain ⟨y₂, hy₂V, hy₂⟩ := hY₀.inter_open_nonempty V₂ hV₂ ⟨b₂, hb₂⟩
  -- z_i(k) = x_i + S_k y_i → x_i and T^{n_k} z_i(k) → y_i
  have hz : ∀ {x y : X}, x ∈ X₀ → y ∈ Y₀ →
      Tendsto (fun k => x + S k y) atTop (𝓝 x) ∧
      Tendsto (fun k => (⇑T)^[n k] (x + S k y)) atTop (𝓝 y) := by
    intro x y hx hy
    refine ⟨by simpa using tendsto_const_nhds.add (hS y hy), ?_⟩
    have : (fun k => (⇑T)^[n k] (x + S k y)) =
        fun k => (⇑T)^[n k] x + (⇑T)^[n k] (S k y) := by
      funext k; simp only [iterate_eq_pow, map_add]
    rw [this]
    simpa using (hTx x hx).add (hTS y hy)
  obtain ⟨h1a, h1b⟩ := hz hx₁ hy₁
  obtain ⟨h2a, h2b⟩ := hz hx₂ hy₂
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ :=
    ((h1a.eventually (hU₁.mem_nhds hx₁U)).and ((h2a.eventually (hU₂.mem_nhds hx₂U)).and
      ((h1b.eventually (hV₁.mem_nhds hy₁V)).and (h2b.eventually (hV₂.mem_nhds hy₂V))))).exists
  refine ⟨n k, _, ⟨(x₁ + S k y₁, x₂ + S k y₂), hUU ⟨hk1, hk2⟩, rfl⟩, ?_⟩
  rw [Prod.map_iterate]
  exact hVV ⟨hk3, hk4⟩

omit [IsTopologicalAddGroup X] in
/-- Balance passes to powers: `β(Tⁿx, y) = β(x, Tⁿy)`. -/
theorem IsBalanced.iterate {β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ} {T : X →L[ℂ] X} (hβ : IsBalanced β T)
    (n : ℕ) (x y : X) : β ((⇑T)^[n] x) y = β x ((⇑T)^[n] y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hβ, ih]
    rw [← Function.iterate_succ_apply' (⇑T) n y]
    rw [Function.iterate_succ_apply]

/-- **Paper Lemma 2.2(b).** A nonzero jointly continuous bilinear form balanced for `T` prevents
`T` from being weakly mixing. -/
theorem not_weaklyMixing_of_balanced (T : X →L[ℂ] X) (β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hcont : Continuous fun p : X × X => β p.1 p.2) (hβ0 : β ≠ 0) (hβ : IsBalanced β T) :
    ¬ IsWeaklyMixing T := by
  -- a pair with β(a, b) = 1
  obtain ⟨a, b, hab⟩ : ∃ a b, β a b = 1 := by
    by_contra hne
    push Not at hne
    apply hβ0
    ext x y
    by_contra hxy
    apply hne ((β x y)⁻¹ • x) y
    simp [inv_mul_cancel₀ hxy]
  intro hwm
  -- Φ(w, w') = β(w, w') near 0 and Ψ(w, w') = β(a + w, b + w') near 1
  have hΦ : ∀ᶠ p : X × X in 𝓝 (0, 0), ‖β p.1 p.2‖ < 1 / 2 := by
    have : Tendsto (fun p : X × X => β p.1 p.2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using hcont.tendsto ((0 : X), (0 : X))
    have hn : Tendsto (fun p : X × X => ‖β p.1 p.2‖) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using this.norm
    exact hn.eventually (gt_mem_nhds (by norm_num))
  have hΨ : ∀ᶠ p : X × X in 𝓝 (0, 0), ‖β (a + p.1) (b + p.2) - 1‖ < 1 / 2 := by
    have hc : Continuous fun p : X × X => β (a + p.1) (b + p.2) :=
      hcont.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
    have : Tendsto (fun p : X × X => β (a + p.1) (b + p.2)) (𝓝 (0, 0)) (𝓝 1) := by
      simpa [hab] using hc.tendsto ((0 : X), (0 : X))
    have hn : Tendsto (fun p : X × X => ‖β (a + p.1) (b + p.2) - 1‖) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using (this.sub_const 1).norm
    exact hn.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 (hΦ.and hΨ)
  obtain ⟨W, hWsub, hWo, hW0⟩ := mem_nhds_iff.1 (Filter.inter_mem hW₁ hW₂)
  have key : ∀ w ∈ W, ∀ w' ∈ W, ‖β w w'‖ < 1 / 2 ∧ ‖β (a + w) (b + w') - 1‖ < 1 / 2 :=
    fun w hw w' hw' => by
      have := hW (Set.mk_mem_prod (hWsub hw).1 (hWsub hw').2)
      simpa using this
  -- the open sets U = (a + W) × W and V = W × (b + W)
  set Ua : Set X := (fun x => x - a) ⁻¹' W
  set Vb : Set X := (fun x => x - b) ⁻¹' W
  have hUa : IsOpen Ua := hWo.preimage (continuous_id.sub continuous_const)
  have hVb : IsOpen Vb := hWo.preimage (continuous_id.sub continuous_const)
  obtain ⟨N, ⟨p₁, p₂⟩, ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩, ⟨hTx, hTy⟩⟩ := hwm (Ua ×ˢ W) (W ×ˢ Vb)
    (hUa.prod hWo) (hWo.prod hVb) ⟨(a, 0), by simp [Ua, hW0], hW0⟩
    ⟨(0, b), hW0, by simp [Vb, hW0]⟩
  rw [Prod.map_iterate] at hxy
  simp only [Prod.map, Prod.mk.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  simp only at hx hTy
  have h1 := (key _ hTx _ hy).1
  have h2 := (key _ hx _ hTy).2
  simp only [add_sub_cancel] at h2
  rw [hβ.iterate] at h1
  have : (1 : ℝ) ≤ ‖β x ((⇑T)^[N] y)‖ + ‖β x ((⇑T)^[N] y) - 1‖ := by
    have := norm_sub_le (β x ((⇑T)^[N] y)) (β x ((⇑T)^[N] y) - 1)
    simpa using this
  linarith

/-- Hence a nonzero balanced form rules out the Hypercyclicity Criterion. -/
theorem not_HC_of_balanced (T : X →L[ℂ] X) (β : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hcont : Continuous fun p : X × X => β p.1 p.2) (hβ0 : β ≠ 0) (hβ : IsBalanced β T) :
    ¬ SatisfiesHC T := fun h =>
  not_weaklyMixing_of_balanced T β hcont hβ0 hβ (weaklyMixing_of_HC T h)

end InvSubset

