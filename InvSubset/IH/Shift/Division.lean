import InvSubset.IH.Shift.Blaschke

/-!
# Division by `Θ`

Paper labels: `eq:cv-division` (6.5), `sec:conversion` (Section 6).

Paper (`sec_conversion.tex`), Section 6, "Notation for this section", with distinct
`z_1, …, z_L ∈ 𝔻`:

> We claim that
> (6.5) `‖ΘF‖ = ‖F‖` for `F ∈ ℓ²`, and every `F ∈ ℓ²` with `F(z_1) = … = F(z_L) = 0` is of the form
> `F = ΘG` with `G ∈ ℓ²` and `‖G‖ = ‖F‖`. The first assertion holds because `U` is an isometry. For
> the second let first `L = 1` and `a = z_1`, and put `G = (I - \bar a U) U^* (I - a U^*)⁻¹ F`.
> [...] Therefore `Θ_a(U)G = (U - a) U^* (I - a U^*)⁻¹ F = F`, and `‖G‖ = ‖Θ_a(U)G‖ = ‖F‖`. In
> general write `F = Θ_{z_1} G_1` in this way. Then `F(z) = Θ_{z_1}(z) G_1(z)` for `|z| < 1`, so
> `G_1` vanishes at `z_2, …, z_L`, and induction on `L` gives (6.5).

**Lean.** `kvec a = (\bar a^j)_j`, so that `F(a) = Σ_j a^j [F]_j = ⟨F, k_a⟩` (`hasSum_inner_kvec`),
and `F(a) = 0` reads `⟪kvec a, F⟫_ℂ = 0`. Mathlib's inner product is linear in the *second*
variable, so the paper's `⟨F, k_a⟩` is `⟪kvec a, F⟫_ℂ`.
* The first assertion of (6.5) is `norm_blaschkeProd_apply` (`Blaschke.lean`) with `norm_Sh_apply`.
* The second is `exists_eq_blaschkeProd`. `forall_inner_kvec_eq_zero_iff` states it as an
  equivalence; the converse, `(ΘG)(z_k) = 0`, is used in the paper too, in the next subsection.
* One node: `divQuot a F` is the paper's `G`; `Sh_sub_smul_adjoint_inverse`, `blaschke_quot`,
  `norm_quot`.
* `inner_kvec_blaschke`, `inner_kvec_blaschkeProd`: `(Θ_a G)(b) = Θ_a(b) G(b)`,
  `(ΘG)(b) = Θ(b) G(b)`.

The proof is the paper's: the same quotient, and induction over the nodes.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

local notation "ℓ²(" ι ")" => lp (fun _ : ι => ℂ) 2

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul

/-! ### The vectors `k_a` -/

/-- `k_a = (\bar a^j)_j` for `|a| < 1`; for `|a| ≥ 1` the value is the dummy `0`. -/
def kvec (a : ℂ) : ℓ²(ℕ) :=
  if h : ‖a‖ < 1 then ⟨fun j => conj a ^ j, memℓp_two <| by
    simp only [norm_pow, RCLike.norm_conj, ← pow_mul, mul_comm _ 2]
    simp only [pow_mul]
    exact summable_geometric_of_lt_one (by positivity) (pow_lt_one₀ (norm_nonneg a) h two_ne_zero)⟩
  else 0

variable {a : ℂ}

theorem kvec_apply (ha : ‖a‖ < 1) (j : ℕ) : kvec a j = conj a ^ j := by
  rw [kvec, dite_eq_left ha]

/-- `⟨F, k_a⟩ = Σ_j F_j a^j`, the value at `a` of the power series of `F`. -/
theorem hasSum_inner_kvec (ha : ‖a‖ < 1) (F : ℓ²(ℕ)) :
    HasSum (fun j => F j * a ^ j) ⟪kvec a, F⟫_ℂ := by
  simpa [kvec_apply ha, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) (kvec a) F

/-- `U^* k_a = \bar a k_a`. -/
theorem adjoint_Sh_kvec (ha : ‖a‖ < 1) : adjoint Sh (kvec a) = conj a • kvec a := by
  ext j; simp [kvec_apply ha, lp_smul_apply, pow_succ']

theorem inner_kvec_Sh (ha : ‖a‖ < 1) (F : ℓ²(ℕ)) : ⟪kvec a, Sh F⟫_ℂ = a * ⟪kvec a, F⟫_ℂ := by
  rw [← adjoint_inner_left, adjoint_Sh_kvec ha, inner_smul_left]; simp

theorem norm_smul_one_le (ha : ‖a‖ < 1) : ‖a • (1 : ℂ →L[ℂ] ℂ)‖ ≤ 1 := by
  rw [norm_smul, norm_one, mul_one]; exact ha.le

/-- On `ℂ`, `Θ_a(b)` is multiplication by the number `(b - a)/(1 - \bar a b)`. -/
theorem blaschke_scalar (ha : ‖a‖ < 1) {b : ℂ} (hb : ‖b‖ < 1) (x : ℂ) :
    blaschke a (b • (1 : ℂ →L[ℂ] ℂ)) x = (b - a) / (1 - conj a * b) * x := by
  have hne : 1 - conj a * b ≠ 0 := by
    intro h
    have h1 : ‖conj a * b‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h := blaschke_apply_one_sub ha (norm_smul_one_le hb) (x / (1 - conj a * b))
  have h1 : (1 - conj a • (b • (1 : ℂ →L[ℂ] ℂ))) (x / (1 - conj a * b)) = x := by
    simp; field_simp
  rw [h1] at h
  rw [h]; simp; field_simp

/-- `⟨Θ_a(U)G, k_b⟩ = ((b - a)/(1 - \bar a b)) ⟨G, k_b⟩`: evaluation at `b` is multiplicative. -/
theorem inner_kvec_blaschke (ha : ‖a‖ < 1) {b : ℂ} (hb : ‖b‖ < 1) (G : ℓ²(ℕ)) :
    ⟪kvec b, blaschke a Sh G⟫_ℂ = (b - a) / (1 - conj a * b) * ⟪kvec b, G⟫_ℂ := by
  have h := comp_blaschke ha norm_Sh_le_one (norm_smul_one_le hb) (D := innerSL ℂ (kvec b))
    (by ext F; simp [inner_kvec_Sh hb])
  have h1 := congrArg (fun T : ℓ²(ℕ) →L[ℂ] ℂ => T G) h
  simpa [blaschke_scalar ha hb] using h1

/-! ### Division by one factor -/

theorem isUnit_one_sub_smul_adjoint_Sh (ha : ‖a‖ < 1) : IsUnit (1 - a • adjoint Sh) := by
  have h := isUnit_one_sub_smul (a := conj a) (by simpa using ha) (V := adjoint Sh)
    ((LinearIsometryEquiv.norm_map adjoint Sh).trans_le norm_Sh_le_one)
  simpa using h

/-- The quotient in the proof of (6.5): `G = (1 - \bar a U) U^* (1 - a U^*)⁻¹ F`. -/
def divQuot (a : ℂ) (F : ℓ²(ℕ)) : ℓ²(ℕ) :=
  (1 - conj a • Sh) (adjoint Sh (Ring.inverse (1 - a • adjoint Sh) F))

/-- `(U - a) U^* (1 - a U^*)⁻¹ F = F - ⟨F, k_a⟩ e₀`. -/
theorem Sh_sub_smul_adjoint_inverse (ha : ‖a‖ < 1) (F : ℓ²(ℕ)) :
    (Sh - a • 1) (adjoint Sh (Ring.inverse (1 - a • adjoint Sh) F)) =
      F - ⟪kvec a, F⟫_ℂ • e0 := by
  set X := Ring.inverse (1 - a • adjoint Sh) F with hX
  have hF : F = X - a • adjoint Sh X := by
    have := congrArg (fun T : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) => T F)
      (Ring.mul_inverse_cancel _ (isUnit_one_sub_smul_adjoint_Sh ha))
    simpa [← hX] using this.symm
  have hk : kvec a - conj a • Sh (kvec a) = e0 := by
    ext j; cases j <;> simp [kvec_apply ha, lp_sub_apply, lp_smul_apply, pow_succ']
  have h0 : ⟪kvec a, F⟫_ℂ = X 0 := by
    rw [← inner_e0_left X, ← hk, hF, inner_sub_right, inner_sub_left, inner_smul_right,
      inner_smul_left, adjoint_inner_right]
    simp
  rw [h0]
  conv_rhs => rw [hF]
  simp only [sub_apply, smul_apply, Sh_adjoint_Sh]
  abel

/-- (6.5) for one node: if `F ⊥ k_a`, then `F = Θ_a(U) G` with `G = divQuot a F`. -/
theorem blaschke_quot (ha : ‖a‖ < 1) {F : ℓ²(ℕ)} (hF : ⟪kvec a, F⟫_ℂ = 0) :
    blaschke a Sh (divQuot a F) = F := by
  rw [divQuot, blaschke_apply_one_sub ha norm_Sh_le_one, Sh_sub_smul_adjoint_inverse ha, hF]
  simp

/-- (6.5) for one node: `‖G‖ = ‖F‖`. -/
theorem norm_quot (ha : ‖a‖ < 1) {F : ℓ²(ℕ)} (hF : ⟪kvec a, F⟫_ℂ = 0) : ‖divQuot a F‖ = ‖F‖ := by
  rw [← norm_blaschke_apply ha norm_Sh_apply (divQuot a F), blaschke_quot ha hF]

/-! ### Division by `Θ`: (6.5) -/

/-- `⟨Θ(U)G, k_b⟩ = Θ(b) ⟨G, k_b⟩`. -/
theorem inner_kvec_blaschkeProd {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {b : ℂ}
    (hb : ‖b‖ < 1) (G : ℓ²(ℕ)) :
    ⟪kvec b, blaschkeProd z Sh G⟫_ℂ =
      (∏ k, (b - z k) / (1 - conj (z k) * b)) * ⟪kvec b, G⟫_ℂ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [blaschkeProd_succ, mul_apply_eq_comp, inner_kvec_blaschke (hz 0) hb, ih fun k => hz _,
      Fin.prod_univ_succ, mul_assoc]

/-- **(6.5)**, existence: for distinct nodes, `F ⊥ k_{z_k}` for all `k` gives `F = Θ(U)G`. -/
theorem exists_eq_blaschkeProd {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1)
    (hinj : Function.Injective z) {F : ℓ²(ℕ)} (hF : ∀ k, ⟪kvec (z k), F⟫_ℂ = 0) :
    ∃ G, F = blaschkeProd z Sh G ∧ ‖G‖ = ‖F‖ := by
  suffices h : ∃ G, F = blaschkeProd z Sh G by
    obtain ⟨G, hG⟩ := h
    exact ⟨G, hG, by rw [hG, norm_blaschkeProd_apply hz norm_Sh_apply]⟩
  induction L generalizing F with
  | zero => exact ⟨F, by simp⟩
  | succ L ih =>
    have hq := blaschke_quot (hz 0) (hF 0)
    obtain ⟨G, hG⟩ := ih (z := fun k => z k.succ) (fun k => hz _)
      (hinj.comp (Fin.succ_injective L)) (F := divQuot (z 0) F) fun k => by
        have h := inner_kvec_blaschke (hz 0) (hz k.succ) (divQuot (z 0) F)
        rw [hq, hF, eq_comm, mul_eq_zero, div_eq_zero_iff, sub_eq_zero] at h
        rcases h with (h | h) | h
        · exact absurd (hinj h) (Fin.succ_ne_zero k)
        · exfalso
          have h1 : ‖conj (z 0) * z k.succ‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
          rw [norm_mul, RCLike.norm_conj] at h1
          nlinarith [norm_nonneg (z 0), norm_nonneg (z k.succ), hz 0, hz k.succ]
        · exact h
    exact ⟨G, by rw [blaschkeProd_succ, mul_apply_eq_comp, ← hG, hq]⟩

/-- **(6.5)** as an equivalence, for distinct nodes `z_1, …, z_L` in the disc: `F` vanishes at the
nodes if and only if `F = Θ(U)G` for some `G`, and then `‖G‖ = ‖F‖`. -/
theorem forall_inner_kvec_eq_zero_iff {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1)
    (hinj : Function.Injective z) (F : ℓ²(ℕ)) :
    (∀ k, ⟪kvec (z k), F⟫_ℂ = 0) ↔ ∃ G, F = blaschkeProd z Sh G ∧ ‖G‖ = ‖F‖ := by
  refine ⟨exists_eq_blaschkeProd hz hinj, ?_⟩
  rintro ⟨G, rfl, -⟩ k
  rw [inner_kvec_blaschkeProd hz (hz k), Finset.prod_eq_zero (Finset.mem_univ k) (by simp),
    zero_mul]

end InvSubset
