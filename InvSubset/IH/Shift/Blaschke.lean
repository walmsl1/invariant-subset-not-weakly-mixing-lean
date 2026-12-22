import Mathlib

/-!
# Blaschke factors of an operator, the shift on `ℓ²`, and the bound on `ϑ`

Paper labels: `eq:cv-blaschke` (6.4), `eq:cv-vartheta` (6.10), `sec:conversion` (Section 6),
 `subsec:cv-model` (Section 6.1).

Paper (`sec_conversion.tex`), Section 6, "Notation for this section":

> *Blaschke factors of an operator.* For `a` in the open unit disc `𝔻` and an operator `V` on a Hilbert space with
> `‖V‖ ≤ 1` put `Θ_a(V) = (V - a)(I - \bar a V)⁻¹`. For every vector `x`,
> (6.4) `‖(V - a)x‖² - ‖(I - \bar a V)x‖² = (1 - |a|²)(‖Vx‖² - ‖x‖²)`, as one sees by expanding the
> two squares. Hence `Θ_a(V)` is a contraction, and it is an isometry if `V` is an isometry. Now let
> `z_1, …, z_L ∈ 𝔻` be distinct, and let `Θ(z) = ∏_{k=1}^L (z - z_k)/(1 - \bar z_k z)`,
> `Θ(V) = ∏_{k=1}^L Θ_{z_k}(V)` (the factors commute). [...] In particular `Θ(U)F = ΘF` for
> `F ∈ ℓ²`, the product of the power series.

Paper, Section 6.1, where `z_k = ζ_k/ρ` and `0 < |ζ_k| ≤ ρ_1 < ρ`:

> (6.10)  Let `ϑ = Σ_{i<d} |[Θ]_i|`;  then  `0 < ϑ ≤ d 2^d ((ρ + 2ρ_1)/(2ρ + ρ_1))^L`.

**Lean.**
* `blaschke a V` is `Θ_a(V)`, and `blaschkeProd z V` is `Θ(V)`, for nodes `z : Fin L → ℂ`.
  Distinctness of the nodes is not needed in this file.
* (6.4) is `norm_blaschke_identity`. Hence `Θ_a(V)` and `Θ(V)` are contractions if `V` is one
  (`norm_blaschke_le_one`, `norm_blaschkeProd_le_one`) and isometries if `V` is one
  (`norm_blaschke_apply`, `norm_blaschkeProd_apply`).
* `comp_blaschkeProd`: if `DV = WD`, then `D Θ(V) = Θ(W) D`. It is used with `D = V`, with
  `D = diag(r^i)` (`diagPow_comp_blaschkeProd`), with the functional `F ↦ F(b)` (`Division.lean`),
  and with the inclusion of `ℓ²(ℕ)` into `ℓ²(ℤ)` (`Pairing.lean`).
* `Sh` is the paper's `U`, the unilateral shift on `ℓ²(ℕ)`; `e0` is the paper's `𝟏`, `theta z = Θ(U)𝟏` is the
  sequence `([Θ]_i)_i`, and `blaschkeProd_Sh_apply` is `Θ(U)F = ΘF`, in coordinates.
* (6.10) is `sum_norm_theta_pos` and `sum_norm_theta_le`.

**Where the route differs from the paper's** (`DEVIATIONS.md`, Sh1 and Sh2). `[Θ]_i` is defined as a
coordinate of `Θ(U)𝟏`, not as a Taylor coefficient of a rational function, and the series
`Θ(V) = Σ_n [Θ]_n V^n` is replaced by `comp_blaschkeProd`. For (6.10) the paper bounds `|Θ|` on the
circle `|z| = 1/2` and uses Cauchy's estimates; Lean bounds `‖Θ(½ U)‖`
(`norm_blaschkeProd_smul_le`) and uses `2^{-i} [Θ]_i = [Θ(½ U)𝟏]_i`. Both rest on the same
identity, for the number `z` in the paper and for the operator `V`, that is (6.4), here; and they
give the same constant. Manuscript to follow: no. The bound for one coefficient (`norm_theta_le`)
has the factor `2^i`, and `Σ_{i<d} 2^i < 2^d`, so the factor `d` in (6.10) is not needed. It is kept
here as in the paper.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

/-- `ℓ²(ι)`; for `ι = ℕ` this is the paper's `ℓ²(ℕ₀)`. -/
local notation "ℓ²(" ι ")" => lp (fun _ : ι => ℂ) 2

/-! ### Blaschke factors of a contraction -/

section Factor

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- `Θ_a(V) = (V - a)(1 - \bar a V)⁻¹`, for an operator `V` with `‖V‖ ≤ 1` and `|a| < 1`. -/
def blaschke (a : ℂ) (V : H →L[ℂ] H) : H →L[ℂ] H :=
  (V - a • 1) * Ring.inverse (1 - conj a • V)

/-- The identity (6.4) for two vectors; the case `y = V x` is `norm_blaschke_identity`. -/
theorem norm_sub_smul_sq_sub (a : ℂ) (x y : H) :
    ‖y - a • x‖ ^ 2 - ‖x - conj a • y‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ, norm_smul, norm_smul, inner_smul_right, inner_smul_right,
    RCLike.norm_conj, ← inner_conj_symm x y]
  have : RCLike.re (a * conj ⟪x, y⟫_ℂ) = RCLike.re (conj a * ⟪x, y⟫_ℂ) := by
    rw [← RCLike.conj_re (conj a * ⟪x, y⟫_ℂ)]; simp
  rw [inner_conj_symm] at this ⊢
  rw [this]; ring

/-- **(6.4)**: `‖(V - a)x‖² - ‖(1 - \bar a V)x‖² = (1 - |a|²)(‖Vx‖² - ‖x‖²)`,
for every operator `V` and every `a`. -/
theorem norm_blaschke_identity (a : ℂ) (V : H →L[ℂ] H) (x : H) :
    ‖(V - a • 1) x‖ ^ 2 - ‖(1 - conj a • V) x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (‖V x‖ ^ 2 - ‖x‖ ^ 2) := by
  simpa using norm_sub_smul_sq_sub a x (V x)

variable [CompleteSpace H] [CompleteSpace H']

theorem isUnit_one_sub_smul {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    IsUnit (1 - conj a • V) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul, RCLike.norm_conj]
  nlinarith [norm_nonneg a, norm_nonneg V]

/-- `Θ_a(V)(1 - \bar a V) = V - a`. -/
theorem blaschke_mul_one_sub {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    blaschke a V * (1 - conj a • V) = V - a • 1 := by
  rw [blaschke, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_one_sub_smul ha hV), mul_one]

theorem blaschke_apply_one_sub {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (x : H) :
    blaschke a V ((1 - conj a • V) x) = (V - a • 1) x := by
  rw [← blaschke_mul_one_sub ha hV]; rfl

theorem exists_eq_one_sub_apply {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (x : H) :
    ∃ y, x = (1 - conj a • V) y := by
  refine ⟨Ring.inverse (1 - conj a • V) x, ?_⟩
  have := congrArg (fun T : H →L[ℂ] H => T x)
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_smul ha hV))
  exact this.symm

/-- `Θ_a(V)` is a contraction if `V` is one (pointwise form). -/
theorem norm_blaschke_apply_le {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) (x : H) :
    ‖blaschke a V x‖ ≤ ‖x‖ := by
  obtain ⟨y, rfl⟩ := exists_eq_one_sub_apply ha hV x
  rw [blaschke_apply_one_sub ha hV]
  have h := norm_blaschke_identity a V y
  have h1 : ‖V y‖ ≤ ‖y‖ := by simpa using V.le_of_opNorm_le hV y
  have h2 : ‖V y‖ ^ 2 ≤ ‖y‖ ^ 2 := by gcongr
  have h3 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha.le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith

/-- `‖Θ_a(V)‖ ≤ 1` if `‖V‖ ≤ 1`. -/
theorem norm_blaschke_le_one {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) :
    ‖blaschke a V‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by simpa using norm_blaschke_apply_le ha hV x

omit [CompleteSpace H] [CompleteSpace H'] in
/-- An operator that preserves norms is a contraction. -/
theorem opNorm_le_one_of_norm_map {V : H →L[ℂ] H'} (hV : ∀ x, ‖V x‖ = ‖x‖) : ‖V‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by simp [hV]

/-- `Θ_a(V)` is an isometry if `V` is one. -/
theorem norm_blaschke_apply {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ∀ x, ‖V x‖ = ‖x‖)
    (x : H) : ‖blaschke a V x‖ = ‖x‖ := by
  have hV1 := opNorm_le_one_of_norm_map hV
  obtain ⟨y, rfl⟩ := exists_eq_one_sub_apply ha hV1 x
  rw [blaschke_apply_one_sub ha hV1]
  have h := norm_blaschke_identity a V y
  rw [hV y, sub_self, mul_zero, sub_eq_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- `‖Θ_a(rV)‖ ≤ (r + |a|)/(1 + r|a|)` for `0 ≤ r ≤ 1` and every contraction `V`. In the
proof of (6.10) the paper has this bound for the number `z`, `|z| = r = 1/2`, in place of `rV`. -/
theorem norm_blaschke_smul_le {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖blaschke a ((r : ℂ) • V)‖ ≤ (r + ‖a‖) / (1 + r * ‖a‖) := by
  have hA := norm_nonneg a
  have hden : 0 < 1 + r * ‖a‖ := by positivity
  have hrV : ‖(r : ℂ) • V‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_mul hr1 hV (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  obtain ⟨y, rfl⟩ := exists_eq_one_sub_apply ha hrV x
  rw [blaschke_apply_one_sub ha hrV]
  have h := norm_blaschke_identity a ((r : ℂ) • V) y
  have h1 : ‖((r : ℂ) • V) y‖ ≤ r * ‖y‖ := by
    rw [smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    gcongr
    simpa using V.le_of_opNorm_le hV y
  have hD : ‖(1 - conj a • ((r : ℂ) • V)) y‖ ≤ (1 + r * ‖a‖) * ‖y‖ := by
    calc ‖(1 - conj a • ((r : ℂ) • V)) y‖ = ‖y - conj a • ((r : ℂ) • V) y‖ := by simp
      _ ≤ ‖y‖ + ‖a‖ * (r * ‖y‖) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, RCLike.norm_conj]
          gcongr
      _ = _ := by ring
  set N := ‖((r : ℂ) • V - a • 1) y‖
  set D := ‖(1 - conj a • ((r : ℂ) • V)) y‖
  have hD0 : 0 ≤ D := norm_nonneg _
  have h2 : ‖((r : ℂ) • V) y‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by gcongr
  have h3 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
  have h4 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hD2 : D ^ 2 ≤ ((1 + r * ‖a‖) * ‖y‖) ^ 2 := by gcongr
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
  have h5 : N ^ 2 ≤ D ^ 2 - (1 - ‖a‖ ^ 2) * (1 - r ^ 2) * ‖y‖ ^ 2 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left hD2 (mul_nonneg h3 h4)
  nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (1 + r * ‖a‖))]

/-- Blaschke factors respect intertwining operators: if `DV = WD`, then `D Θ_a(V) = Θ_a(W) D`. -/
theorem comp_blaschke {a : ℂ} (ha : ‖a‖ < 1) {V : H →L[ℂ] H} (hV : ‖V‖ ≤ 1) {W : H' →L[ℂ] H'}
    (hW : ‖W‖ ≤ 1) {D : H →L[ℂ] H'} (hD : D ∘L V = W ∘L D) :
    D ∘L blaschke a V = blaschke a W ∘L D := by
  ext x
  obtain ⟨y, rfl⟩ := exists_eq_one_sub_apply ha hV x
  have hDy : D (V y) = W (D y) := congrArg (fun T : H →L[ℂ] H' => T y) hD
  have h1 : D ((1 - conj a • V) y) = (1 - conj a • W) (D y) := by simp [hDy]
  rw [comp_apply, comp_apply, blaschke_apply_one_sub ha hV, h1, blaschke_apply_one_sub ha hW]
  simp [hDy]

/-! ### Finite products -/

/-- `Θ(V) = ∏_k Θ_{z_k}(V)`, the product being taken in the order of the indices (the factors
commute). `Θ(U)` is multiplication by the paper's Blaschke product `Θ`. -/
def blaschkeProd {L : ℕ} (z : Fin L → ℂ) (V : H →L[ℂ] H) : H →L[ℂ] H :=
  (List.ofFn fun k => blaschke (z k) V).prod

omit [CompleteSpace H] in
@[simp] theorem blaschkeProd_zero (z : Fin 0 → ℂ) (V : H →L[ℂ] H) : blaschkeProd z V = 1 := by
  simp [blaschkeProd]

omit [CompleteSpace H] in
theorem blaschkeProd_succ {L : ℕ} (z : Fin (L + 1) → ℂ) (V : H →L[ℂ] H) :
    blaschkeProd z V = blaschke (z 0) V * blaschkeProd (fun k => z k.succ) V := by
  simp [blaschkeProd, List.ofFn_succ]

/-- If `DV = WD`, then `D Θ(V) = Θ(W) D`. -/
theorem comp_blaschkeProd {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) {W : H' →L[ℂ] H'} (hW : ‖W‖ ≤ 1) {D : H →L[ℂ] H'} (hD : D ∘L V = W ∘L D) :
    D ∘L blaschkeProd z V = blaschkeProd z W ∘L D := by
  induction L with
  | zero => ext x; simp
  | succ L ih =>
    have h1 := comp_blaschke (hz 0) hV hW hD
    have h2 := ih (z := fun k => z k.succ) fun k => hz _
    rw [blaschkeProd_succ, blaschkeProd_succ, mul_def, mul_def, ← comp_assoc, h1, comp_assoc, h2,
      comp_assoc]

/-- `Θ(V)` commutes with every operator that commutes with `V`, in particular with `V`. -/
theorem blaschkeProd_commute {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V D : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) (hD : Commute D V) : Commute D (blaschkeProd z V) :=
  comp_blaschkeProd hz hV hV hD

theorem blaschkeProd_apply_comm {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) (x : H) : blaschkeProd z V (V x) = V (blaschkeProd z V x) :=
  congrArg (fun T : H →L[ℂ] H => T x) (blaschkeProd_commute hz hV (Commute.refl V)).eq.symm

/-- `Θ(V)` is a contraction if `V` is one. -/
theorem norm_blaschkeProd_le_one {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) : ‖blaschkeProd z V‖ ≤ 1 := by
  induction L with
  | zero => rw [blaschkeProd_zero]; exact norm_id_le
  | succ L ih =>
    rw [blaschkeProd_succ]
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_blaschke_le_one (hz 0) hV)
      (ih fun k => hz _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- `Θ(V)` is an isometry if `V` is one. -/
theorem norm_blaschkeProd_apply {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ∀ x, ‖V x‖ = ‖x‖) (x : H) : ‖blaschkeProd z V x‖ = ‖x‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [blaschkeProd_succ, mul_apply_eq_comp, norm_blaschke_apply (hz 0) hV]
    exact ih fun k => hz _

theorem inner_blaschkeProd_apply {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ∀ x, ‖V x‖ = ‖x‖) (x y : H) :
    ⟪blaschkeProd z V x, blaschkeProd z V y⟫_ℂ = ⟪x, y⟫_ℂ :=
  LinearIsometry.inner_map_map
    (⟨(blaschkeProd z V).toLinearMap, norm_blaschkeProd_apply hz hV⟩ : H →ₗᵢ[ℂ] H) x y

/-- The same bound for products: `‖Θ(rV)‖ ≤ ∏_k (r + |z_k|)/(1 + r|z_k|)`. -/
theorem norm_blaschkeProd_smul_le {L : ℕ} {z : Fin L → ℂ} (hz : ∀ k, ‖z k‖ < 1) {V : H →L[ℂ] H}
    (hV : ‖V‖ ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖blaschkeProd z ((r : ℂ) • V)‖ ≤ ∏ k, (r + ‖z k‖) / (1 + r * ‖z k‖) := by
  induction L with
  | zero => rw [blaschkeProd_zero, Fin.prod_univ_zero]; exact norm_id_le
  | succ L ih =>
    rw [blaschkeProd_succ, Fin.prod_univ_succ]
    refine (norm_mul_le _ _).trans ?_
    have h1 := norm_blaschke_smul_le (hz 0) hV hr0 hr1
    exact mul_le_mul h1 (ih fun k => hz _) (norm_nonneg _) ((norm_nonneg _).trans h1)

end Factor

/-! ### Extension by zero, the shift, diagonal operators -/

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul

section Extend

variable {ι κ : Type*}

/-! Coordinates of sums and multiples (Mathlib's `lp.coeFn_add` etc. speak of the whole function and
leave a sum in the type synonym `PreLp`, where `Pi.add_apply` does not fire). -/

theorem lp_add_apply (F G : ℓ²(ι)) (i : ι) : (F + G) i = F i + G i := rfl
theorem lp_sub_apply (F G : ℓ²(ι)) (i : ι) : (F - G) i = F i - G i := rfl
theorem lp_neg_apply (F : ℓ²(ι)) (i : ι) : (-F) i = -F i := rfl
theorem lp_smul_apply (c : ℂ) (F : ℓ²(ι)) (i : ι) : (c • F) i = c * F i := rfl

theorem lp_two_summable (F : ℓ²(ι)) : Summable fun i => ‖F i‖ ^ 2 := by
  simpa using (lp.memℓp F).summable (by simp)

theorem lp_two_hasSum (F : ℓ²(ι)) : HasSum (fun i => ‖F i‖ ^ 2) (‖F‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by simp) F

theorem memℓp_two {f : ι → ℂ} (hf : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp (E := fun _ : ι => ℂ) f 2 :=
  memℓp_gen (by simpa using hf)

theorem extend_norm_sq (e : ι → κ) (F : ι → ℂ) (he : Function.Injective e) :
    (∀ x ∉ Set.range e, ‖Function.extend e F 0 x‖ ^ 2 = 0) ∧
      ((fun x => ‖Function.extend e F 0 x‖ ^ 2) ∘ e = fun i => ‖F i‖ ^ 2) := by
  constructor
  · intro x hx
    rw [Function.extend_apply' _ _ _ (by simpa using hx)]; simp
  · funext i; simp [he.extend_apply]

/-- The function underlying `lpExtend`. -/
def lpExtendFun (e : ι → κ) (he : Function.Injective e) (F : ℓ²(ι)) : ℓ²(κ) :=
  ⟨Function.extend e F 0, memℓp_two <| by
    have h := extend_norm_sq e F he
    rw [← he.summable_iff h.1, h.2]
    exact lp_two_summable F⟩

theorem lpExtendFun_apply (e : ι → κ) (he : Function.Injective e) (F : ℓ²(ι)) (i : ι) :
    lpExtendFun e he F (e i) = F i :=
  he.extend_apply _ _ _

theorem lpExtendFun_apply_of_not (e : ι → κ) (he : Function.Injective e) (F : ℓ²(ι)) {x : κ}
    (hx : ¬∃ i, e i = x) : lpExtendFun e he F x = 0 :=
  Function.extend_apply' _ _ _ hx

/-- Extension by zero along an injective map `e : ι → κ`, an isometry of `ℓ²(ι)` into `ℓ²(κ)`.
The shift, the bilateral shift and the inclusions of `ℓ²(ℕ)` into `ℓ²(ℤ)` are of this form. -/
def lpExtend (e : ι → κ) (he : Function.Injective e) : ℓ²(ι) →ₗᵢ[ℂ] ℓ²(κ) where
  toFun := lpExtendFun e he
  map_add' F G := by
    ext x
    by_cases hx : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := hx
      simp only [lp_add_apply, lpExtendFun_apply]
    · simp only [lp_add_apply, lpExtendFun_apply_of_not e he _ hx, add_zero]
  map_smul' c F := by
    ext x
    by_cases hx : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := hx
      simp only [lp_smul_apply, lpExtendFun_apply, RingHom.id_apply]
    · simp only [lp_smul_apply, lpExtendFun_apply_of_not e he _ hx, mul_zero, RingHom.id_apply]
  norm_map' F := by
    have h := extend_norm_sq e F he
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
    refine (lp_two_hasSum _).unique ?_
    have := lp_two_hasSum F
    rw [← h.2, he.hasSum_iff h.1] at this
    exact this

variable (e : ι → κ) (he : Function.Injective e)

@[simp] theorem lpExtend_apply (F : ℓ²(ι)) (i : ι) : lpExtend e he F (e i) = F i :=
  he.extend_apply _ _ _

theorem lpExtend_apply_of_not (F : ℓ²(ι)) {x : κ} (hx : ∀ i, e i ≠ x) : lpExtend e he F x = 0 :=
  Function.extend_apply' _ _ _ (by simpa using hx)

theorem lpExtend_single [DecidableEq ι] [DecidableEq κ] (i : ι) (c : ℂ) :
    lpExtend e he (lp.single 2 i c) = lp.single 2 (e i) c := by
  ext x
  by_cases hx : ∃ j, e j = x
  · obtain ⟨j, rfl⟩ := hx
    by_cases hj : j = i
    · subst hj; simp
    · rw [lpExtend_apply, lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ (he.ne hj)]
  · push Not at hx
    rw [lpExtend_apply_of_not _ _ _ hx, lp.single_apply_ne _ _ _ (hx i).symm]

/-- The adjoint of extension by zero is restriction. -/
theorem adjoint_lpExtend_apply (G : ℓ²(κ)) (i : ι) :
    adjoint (lpExtend e he).toContinuousLinearMap G i = G (e i) := by
  classical
  have h1 := lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ)
    (adjoint (lpExtend e he).toContinuousLinearMap G)
  have h2 := lp.inner_single_left (𝕜 := ℂ) (e i) (1 : ℂ) G
  rw [adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, lpExtend_single, h2] at h1
  simpa using h1.symm

theorem diag_norm_sq_le {m : ι → ℂ} (hm : ∀ i, ‖m i‖ ≤ 1) (F : ℓ²(ι)) (i : ι) :
    ‖m i * F i‖ ^ 2 ≤ ‖F i‖ ^ 2 := by
  rw [norm_mul]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (hm i)

/-- The diagonal operator with entries `m i`, `|m i| ≤ 1`, as a linear map. -/
def lpDiagₗ (m : ι → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) : ℓ²(ι) →ₗ[ℂ] ℓ²(ι) where
  toFun F := ⟨fun i => m i * F i, memℓp_two <|
    (lp_two_summable F).of_nonneg_of_le (fun _ => by positivity) (diag_norm_sq_le hm F)⟩
  map_add' F G := by ext i; exact mul_add _ _ _
  map_smul' c F := by ext i; exact mul_left_comm _ _ _

/-- The diagonal operator with entries `m i`, `|m i| ≤ 1`. -/
def lpDiag (m : ι → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) : ℓ²(ι) →L[ℂ] ℓ²(ι) :=
  (lpDiagₗ m hm).mkContinuous 1 fun F => by
    rw [one_mul]
    exact le_of_sq_le_sq (hasSum_le (diag_norm_sq_le hm F) (lp_two_hasSum (lpDiagₗ m hm F))
      (lp_two_hasSum F)) (norm_nonneg _)

@[simp] theorem lpDiag_apply (m : ι → ℂ) (hm : ∀ i, ‖m i‖ ≤ 1) (F : ℓ²(ι)) (i : ι) :
    lpDiag m hm F i = m i * F i := rfl

end Extend

/-- The unilateral shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` on `ℓ²(ℕ)`, the paper's `U`. -/
def Sh : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) := (lpExtend Nat.succ Nat.succ_injective).toContinuousLinearMap

@[simp] theorem Sh_apply_zero (F : ℓ²(ℕ)) : Sh F 0 = 0 :=
  lpExtend_apply_of_not Nat.succ Nat.succ_injective F Nat.succ_ne_zero

@[simp] theorem Sh_apply_succ (F : ℓ²(ℕ)) (i : ℕ) : Sh F (i + 1) = F i :=
  lpExtend_apply Nat.succ Nat.succ_injective F i

@[simp] theorem norm_Sh_apply (F : ℓ²(ℕ)) : ‖Sh F‖ = ‖F‖ :=
  (lpExtend Nat.succ Nat.succ_injective).norm_map F

theorem norm_Sh_le_one : ‖Sh‖ ≤ 1 := opNorm_le_one_of_norm_map norm_Sh_apply

@[simp] theorem adjoint_Sh_apply (F : ℓ²(ℕ)) (i : ℕ) : adjoint Sh F i = F (i + 1) :=
  adjoint_lpExtend_apply Nat.succ Nat.succ_injective F i

/-- The first basis vector `e₀` of `ℓ²(ℕ)`. -/
def e0 : ℓ²(ℕ) := lp.single 2 0 (1 : ℂ)

@[simp] theorem e0_apply_zero : e0 0 = 1 := lp.single_apply_self _ _ _

@[simp] theorem e0_apply_succ (i : ℕ) : e0 (i + 1) = 0 :=
  lp.single_apply_ne _ _ _ (Nat.succ_ne_zero i)

@[simp] theorem norm_e0 : ‖e0‖ = 1 := by
  rw [e0, lp.norm_single (by simp)]; simp

@[simp] theorem inner_e0_left (F : ℓ²(ℕ)) : ⟪e0, F⟫_ℂ = F 0 := by
  rw [e0, lp.inner_single_left]; simp

theorem adjoint_Sh_comp_Sh (F : ℓ²(ℕ)) : adjoint Sh (Sh F) = F := by ext i; simp

/-- `U U^* = 1 - e₀ ⊗ e₀^*`. -/
theorem Sh_adjoint_Sh (F : ℓ²(ℕ)) : Sh (adjoint Sh F) = F - F 0 • e0 := by
  ext i; cases i <;> simp [lp_sub_apply, lp_smul_apply]

/-! ### Operators commuting with the shift are convolutions -/

/-- If `T` commutes with `U`, then `(TF)_k = Σ_{l ≤ k} (T e₀)_{k-l} F_l`. -/
theorem apply_of_commute_Sh {T : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ)} (hT : Commute T Sh) (F : ℓ²(ℕ)) (k : ℕ) :
    T F k = ∑ l ∈ Finset.range (k + 1), T e0 (k - l) * F l := by
  have hS (G : ℓ²(ℕ)) : T (Sh G) = Sh (T G) :=
    congrArg (fun A : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) => A G) hT.eq
  have hF (F : ℓ²(ℕ)) : T F = F 0 • T e0 + Sh (T (adjoint Sh F)) := by
    rw [← hS, Sh_adjoint_Sh, map_sub, map_smul]; abel
  induction k generalizing F with
  | zero => rw [hF F]; simp [mul_comm, lp_add_apply, lp_smul_apply]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    rw [hF F]
    simp only [lp_add_apply, lp_smul_apply, Sh_apply_succ, ih, adjoint_Sh_apply,
      Nat.add_sub_add_right, Nat.sub_zero]
    ring

/-! ### The Taylor coefficients of `Θ` and the bound (6.10) -/

section Theta

variable {L : ℕ} {z : Fin L → ℂ}

/-- `θ = Θ(U) e₀`; its `i`-th coordinate is the paper's `[Θ]_i`. -/
def theta (z : Fin L → ℂ) : ℓ²(ℕ) := blaschkeProd z Sh e0

/-- `Θ(U)F = ΘF` in coordinates: `(Θ(U)F)_k = Σ_{l ≤ k} θ_{k-l} F_l`. -/
theorem blaschkeProd_Sh_apply (hz : ∀ k, ‖z k‖ < 1) (F : ℓ²(ℕ)) (k : ℕ) :
    blaschkeProd z Sh F k = ∑ l ∈ Finset.range (k + 1), theta z (k - l) * F l :=
  apply_of_commute_Sh (blaschkeProd_commute hz norm_Sh_le_one (Commute.refl Sh)).symm F k

theorem blaschke_Sh_apply_zero {a : ℂ} (ha : ‖a‖ < 1) (F : ℓ²(ℕ)) :
    blaschke a Sh F 0 = -a * F 0 := by
  obtain ⟨y, rfl⟩ := exists_eq_one_sub_apply ha norm_Sh_le_one F
  rw [blaschke_apply_one_sub ha norm_Sh_le_one]
  simp [lp_sub_apply, lp_smul_apply]

/-- `θ₀ = ∏_k (-z_k)`. -/
theorem theta_zero (hz : ∀ k, ‖z k‖ < 1) : theta z 0 = ∏ k, -z k := by
  unfold theta
  induction L with
  | zero => simp
  | succ L ih =>
    rw [blaschkeProd_succ, mul_apply_eq_comp, blaschke_Sh_apply_zero (hz 0),
      ih fun k => hz _, Fin.prod_univ_succ]

/-- `D_r = diag(r^i)`, `0 ≤ r ≤ 1`. -/
def diagPow (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) :=
  lpDiag (fun i => (r : ℂ) ^ i) fun i => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]; exact pow_le_one₀ hr0 hr1

@[simp] theorem diagPow_apply (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (F : ℓ²(ℕ)) (i : ℕ) :
    diagPow r hr0 hr1 F i = (r : ℂ) ^ i * F i := rfl

/-- `D_r Θ(U) = Θ(r U) D_r`. -/
theorem diagPow_comp_blaschkeProd (hz : ∀ k, ‖z k‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    diagPow r hr0 hr1 ∘L blaschkeProd z Sh =
      blaschkeProd z ((r : ℂ) • Sh) ∘L diagPow r hr0 hr1 := by
  refine comp_blaschkeProd hz norm_Sh_le_one ?_ ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_mul hr1 norm_Sh_le_one (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · ext F i
    cases i with
    | zero => simp [-Complex.coe_smul, lp_smul_apply]
    | succ i => simp [-Complex.coe_smul, lp_smul_apply, pow_succ']; ring

/-- `r^i |θ_i| ≤ ∏_k (r + |z_k|)/(1 + r|z_k|)` for `0 ≤ r ≤ 1`. -/
theorem pow_mul_norm_theta_le (hz : ∀ k, ‖z k‖ < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (i : ℕ) :
    r ^ i * ‖theta z i‖ ≤ ∏ k, (r + ‖z k‖) / (1 + r * ‖z k‖) := by
  have h1 : diagPow r hr0 hr1 e0 = e0 := by ext i; cases i <;> simp
  have h2 : diagPow r hr0 hr1 (theta z) = blaschkeProd z ((r : ℂ) • Sh) e0 := by
    have := congrArg (fun A : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) => A e0) (diagPow_comp_blaschkeProd hz hr0 hr1)
    rwa [comp_apply, comp_apply, h1] at this
  calc r ^ i * ‖theta z i‖ = ‖diagPow r hr0 hr1 (theta z) i‖ := by
        simp [abs_of_nonneg hr0]
    _ ≤ ‖blaschkeProd z ((r : ℂ) • Sh) e0‖ := by
        rw [h2]; exact lp.norm_apply_le_norm (by simp) _ _
    _ ≤ _ := by
        refine (le_opNorm _ _).trans ?_
        rw [norm_e0, mul_one]
        exact norm_blaschkeProd_smul_le hz norm_Sh_le_one hr0 hr1

/-- The bound in (6.10) for one coefficient: `|θ_i| ≤ 2^i ((ρ + 2ρ₁)/(2ρ + ρ₁))^L`. -/
theorem norm_theta_le {ρ ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ < ρ) (hz : ∀ k, ‖z k‖ ≤ ρ₁ / ρ) (i : ℕ) :
    ‖theta z i‖ ≤ 2 ^ i * ((ρ + 2 * ρ₁) / (2 * ρ + ρ₁)) ^ L := by
  have hρ0 : 0 < ρ := hρ₁.trans_lt hρ
  have hz1 (k) : ‖z k‖ < 1 := (hz k).trans_lt ((div_lt_one hρ0).2 hρ)
  have h := pow_mul_norm_theta_le hz1 (r := 1 / 2) (by norm_num) (by norm_num) i
  have h2 : ∏ k, (1 / 2 + ‖z k‖) / (1 + 1 / 2 * ‖z k‖) ≤ ((ρ + 2 * ρ₁) / (2 * ρ + ρ₁)) ^ L := by
    refine (Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    have := (le_div_iff₀ hρ0).1 (hz k)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg (z k)]
  calc ‖theta z i‖ = 2 ^ i * ((1 / 2) ^ i * ‖theta z i‖) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by gcongr; exact h.trans h2

/-- **(6.10), the upper bound**: `ϑ = Σ_{i<d} |[Θ]_i| ≤ d 2^d ((ρ + 2ρ₁)/(2ρ + ρ₁))^L`. -/
theorem sum_norm_theta_le {ρ ρ₁ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ < ρ) (hz : ∀ k, ‖z k‖ ≤ ρ₁ / ρ)
    (d : ℕ) :
    ∑ i ∈ Finset.range d, ‖theta z i‖ ≤ d * 2 ^ d * ((ρ + 2 * ρ₁) / (2 * ρ + ρ₁)) ^ L := by
  have hρ0 : 0 < ρ := hρ₁.trans_lt hρ
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ d * ((ρ + 2 * ρ₁) / (2 * ρ + ρ₁)) ^ L)
    fun i hi => ?_).trans_eq (by simp [mul_assoc])
  refine (norm_theta_le hρ₁ hρ hz i).trans ?_
  gcongr
  · norm_num
  · exact (Finset.mem_range.1 hi).le

/-- **(6.10), the lower bound**: `0 < ϑ` if `d ≥ 1` and no node is `0`. -/
theorem sum_norm_theta_pos (hz : ∀ k, ‖z k‖ < 1) (hz0 : ∀ k, z k ≠ 0) {d : ℕ} (hd : 0 < d) :
    0 < ∑ i ∈ Finset.range d, ‖theta z i‖ := by
  refine Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨0, Finset.mem_range.2 hd, ?_⟩
  rw [norm_pos_iff, theta_zero hz]
  exact Finset.prod_ne_zero_iff.2 fun k _ => neg_ne_zero.2 (hz0 k)

end Theta

end InvSubset
