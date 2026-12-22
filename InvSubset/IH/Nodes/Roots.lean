import Mathlib

/-!
# The roots of `f(ζ)^c = q(ζ)` near `1` (Lemma 6.4 of `inverse_hyp.tex`)

Paper labels: `lem:cv-roots` (Lemma 6.4).

Paper (`sec_conversion.tex`), with `0 < α < 1/2` and `f(z) = (1 - α) + αz`:

  "Let `q` be a polynomial with `q(1) ≠ 0`, and let `s > 0`. There are `b > 0` and an integer
   `c_1 ≥ 1` such that for every integer `c ≥ c_1` the equation `f(ζ)^c = q(ζ)` has at least `bc`
   distinct solutions in the disc `{ζ : |ζ - 1| < s}`."

Lean: `exists_many_roots`. The solutions are the elements of a `Finset ℂ`, and `f(ζ)` is written out
as `((1 - α : ℝ) : ℂ) + (α : ℂ) * ζ`. The hypothesis `α < 1/2` is not used and not assumed. The
condition `c_1 ≥ 1` is not stated; enlarging `c₁` gives it.

**The proof is the paper's**, by the implicit function theorem. With a branch of `log q` near `1`
put `Ψ(ζ,x) = Log f(ζ) - x log q(ζ)`. Then `Ψ(1,0) = 0` and `∂_ζ Ψ(1,0) = α ≠ 0`, so there is
`r > 0` such that for `|x| < r` and `|y| < r` the equation `Ψ(ζ,x) = y` has a solution with
`|ζ - 1| < s`. For an integer `c > 1/r` and an integer `0 ≤ j < rc/(2π)` take `x = 1/c` and
`y = 2πij/c`. Then `c Log f(ζ) = log q(ζ) + 2πij`, hence `f(ζ)^c = q(ζ)`. The solutions for
different `j` are different, because `Ψ(ζ,1/c) = 2πij/c` determines `j`. So `b = r/(2π)`.

The implicit function theorem enters in this form (DEVIATIONS, IH6.2): the map
`(ζ,x) ↦ (Ψ(ζ,x), x)` is strictly differentiable at `(1,0)` with a surjective derivative, so it maps
neighborhoods of `(1,0)` onto neighborhoods of `(0,0)` (`HasStrictFDerivAt.map_nhds_eq_of_surj`).
-/

open Polynomial Filter Topology

noncomputable section

namespace InvSubset

/-- **Lemma 6.4** (`lem:cv-roots`). Let `q(1) ≠ 0` and `s > 0`. There are `b > 0` and `c₁` such that
for every `c ≥ c₁` the equation `((1 - α) + αζ)^c = q(ζ)` has at least `bc` distinct solutions with
`|ζ - 1| < s`. -/
theorem exists_many_roots {α : ℝ} (hα : 0 < α) (q : ℂ[X]) (hq : q.eval 1 ≠ 0) {s : ℝ}
    (hs : 0 < s) :
    ∃ b : ℝ, 0 < b ∧ ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∃ Z : Finset ℂ, b * c ≤ Z.card ∧
      ∀ ζ ∈ Z, ‖ζ - 1‖ < s ∧ (((1 - α : ℝ) : ℂ) + (α : ℂ) * ζ) ^ c = q.eval ζ := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  set f : ℂ → ℂ := fun ζ => ((1 - α : ℝ) : ℂ) + (α : ℂ) * ζ with hf
  have hf1 : f 1 = 1 := by simp [hf]
  -- the branch `g` of `log q` near `1`
  set g : ℂ → ℂ := fun ζ => Complex.log (q.eval ζ / q.eval 1) + Complex.log (q.eval 1) with hg
  have h1 : q.eval 1 / q.eval 1 ∈ Complex.slitPlane := by
    rw [div_self hq]; exact Complex.one_mem_slitPlane
  have hdg : HasStrictDerivAt g (q.derivative.eval 1 / q.eval 1 / (q.eval 1 / q.eval 1)) 1 :=
    (((q.hasStrictDerivAt 1).div_const (q.eval 1)).clog h1).add_const _
  have hdf : HasStrictDerivAt (fun ζ => Complex.log (f ζ)) α 1 := by
    have := (((hasStrictDerivAt_id (1 : ℂ)).const_mul (α : ℂ)).const_add
      ((1 - α : ℝ) : ℂ)).clog (by simp)
    simpa [hf] using this
  -- `(ζ, x) ↦ (Ψ(ζ,x), x)` maps neighborhoods of `(1,0)` onto neighborhoods of `(0,0)`
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun p => (Complex.log (f p.1) - p.2 * g p.1, p.2) with hΨ
  have h0 : Ψ (1, 0) = (0, 0) := by simp [hΨ, hf1]
  have hd := ((hdf.hasStrictFDerivAt.comp ((1 : ℂ), (0 : ℂ)) hasStrictFDerivAt_fst).sub
    ((hasStrictFDerivAt_snd (𝕜 := ℂ) (p := ((1 : ℂ), (0 : ℂ)))).mul
      (hdg.hasStrictFDerivAt.comp ((1 : ℂ), (0 : ℂ)) hasStrictFDerivAt_fst))).prodMk
    (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := ((1 : ℂ), (0 : ℂ))))
  have hmap := HasStrictFDerivAt.map_nhds_eq_of_surj (f := Ψ) hd (by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, e⟩
    refine ⟨((a + e * g 1) / α, e), ?_⟩
    simp
    field_simp
    ring)
  have hU : {p : ℂ × ℂ | ‖p.1 - 1‖ < s ∧ q.eval p.1 ≠ 0 ∧ f p.1 ≠ 0} ∈ 𝓝 ((1 : ℂ), (0 : ℂ)) := by
    have c1 : ContinuousAt (fun p : ℂ × ℂ => ‖p.1 - 1‖) (1, 0) := by fun_prop
    have c2 : ContinuousAt (fun p : ℂ × ℂ => q.eval p.1) (1, 0) :=
      (q.continuous.comp continuous_fst).continuousAt
    have c3 : ContinuousAt (fun p : ℂ × ℂ => f p.1) (1, 0) := by fun_prop
    exact (c1.eventually_lt_const (by simpa using hs)).and
      ((c2.eventually_ne hq).and (c3.eventually_ne (by simp [hf1])))
  have hV := image_mem_map (m := Ψ) hU
  rw [hmap, h0] at hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hπ := Real.pi_pos
  obtain ⟨c₁, hc₁⟩ := exists_nat_gt (1 / r)
  refine ⟨r / (2 * Real.pi), by positivity, c₁, fun c hc => ?_⟩
  have hcR : 1 / r < (c : ℝ) := hc₁.trans_le (by exact_mod_cast hc)
  have hc0 : (0 : ℝ) < c := (by positivity : (0 : ℝ) < 1 / r).trans hcR
  have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hcr : (1 : ℝ) / c < r := (one_div_lt hr hc0).1 hcR
  -- the solution of `Ψ(ζ, 1/c) = 2πij/c`
  have hsol : ∀ j : ℕ, (j : ℝ) < r / (2 * Real.pi) * c → ∃ ζ : ℂ,
      (‖ζ - 1‖ < s ∧ q.eval ζ ≠ 0 ∧ f ζ ≠ 0) ∧
      Complex.log (f ζ) - 1 / c * g ζ = 2 * Real.pi * Complex.I * j / c := fun j hj => by
    have : ((2 * Real.pi * Complex.I * j / c : ℂ), (1 / c : ℂ)) ∈
        Metric.ball ((0 : ℂ), (0 : ℂ)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · simp only [dist_zero_right, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_I,
          Complex.norm_real, Real.norm_of_nonneg hπ.le, Complex.norm_ofNat]
        rw [div_lt_iff₀ hc0]
        calc 2 * Real.pi * 1 * j < 2 * Real.pi * 1 * (r / (2 * Real.pi) * c) := by gcongr
          _ = r * c := by field_simp
      · simpa using hcr
    obtain ⟨⟨ζ, x⟩, hζ, he⟩ := hball this
    simp only [hΨ, Prod.mk.injEq] at he
    exact ⟨ζ, hζ, by rw [← he.2]; exact he.1⟩
  choose! z hz hzw using hsol
  set b : ℝ := r / (2 * Real.pi) with hb
  -- the integers `0 ≤ j < bc`; there are `⌈bc⌉` of them
  have hmem : ∀ j ∈ Finset.range ⌈b * c⌉₊, (j : ℝ) < b * c := fun j hj =>
    Nat.lt_ceil.1 (Finset.mem_range.1 hj)
  refine ⟨(Finset.range ⌈b * c⌉₊).image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact Nat.le_ceil _
    · -- `Ψ(ζ, 1/c) = 2πij/c` determines `j`
      intro j hj k hk hjk
      have hjk : z j = z k := hjk
      have h := (hzw j (hmem j hj)).symm.trans ((hjk ▸ rfl : _ = _).trans (hzw k (hmem k hk)))
      rw [div_left_inj' hc0'] at h
      exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h
  · intro ζ hζ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hζ
    obtain ⟨h1, h2, h3⟩ := hz j (hmem j hj)
    refine ⟨h1, ?_⟩
    have h := hzw j (hmem j hj)
    have h4 : (c : ℂ) * Complex.log (f (z j)) = g (z j) + 2 * Real.pi * Complex.I * j := by
      field_simp at h; linear_combination h
    change f (z j) ^ c = _
    rw [← Complex.exp_log h3, ← Complex.exp_nat_mul, h4, Complex.exp_add,
      (Complex.exp_eq_one_iff (x := 2 * Real.pi * Complex.I * j)).2 ⟨j, by push_cast; ring⟩,
      mul_one, hg]
    simp only [Complex.exp_add]
    rw [Complex.exp_log (div_ne_zero h2 hq), Complex.exp_log hq, div_mul_cancel₀ _ hq]

end InvSubset
