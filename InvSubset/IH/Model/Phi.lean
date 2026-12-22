import InvSubset.IH.Model.Space

/-!
# The map `u ↦ Φ_u` (Lemma 6.1)

Paper labels: `subsec:cv-model` (Section 6.1), `lem:cv-Phi` (Lemma 6.1),
 `prop:cv-model` (Proposition 6.2), `thm:cv-modelform` (Theorem 6.3), `eq:cv-division` (6.5),
 `eq:cv-vartheta` (6.10), `eq:cv-Phi` (6.11), `eq:cv-Delta` (6.12), `eq:cv-Upsilont` (6.13), `eq:cv-Spowers` (6.14).

Paper (`sec_conversion.tex`), Section 6.1:

> (6.10)  Let `ϑ = Σ_{i<d} |[Θ]_i|`;  then  `0 < ϑ ≤ d 2^d ((ρ + 2ρ_1)/(2ρ + ρ_1))^L`.
> With each vector `u = a ⊕ x` of `𝒲` we associate the function
> (6.11)  `Φ_u(z) = Υa(z) + w⁻¹ρ^d z^d Σ_{j≥0} x_j z^j`, where
> `Υa(z) = Σ_{i<d} ⟨t^i a, e_*⟩(ρz)^{d-1-i}`.
> The definition is suggested by the powers of `𝒮`: since `t^d = 0`, the formula (6.14) below and
> `𝒮(0 ⊕ x) = 0 ⊕ ρ U x` give `𝒮^d u = 0 ⊕ wΦ_u` for every `u ∈ 𝒲`.
> The map `Υ` is linear from `K` into the space of polynomials of degree less than `d`. [...] it is a
> bijection. We give the space of polynomials of degree less than `d` the norm of `ℓ²` [...], and put
> (6.12)  `C_Υ = 2√d ‖Υ⁻¹‖ρ max{ρ^{d-1}, ‖Υ‖}`, `Δ = C_Υ ϑ/w`, `ς_p = Σ_{j≥1} |p_j|√j M^{j-1}`
> for a polynomial `p = Σ_j p_j z^j`. The number `C_Υ` depends only on `(K,t)` and `ρ`.
>
> **Lemma 6.1.** (a) The map `u ↦ Φ_u` is a linear bijection of `𝒲` onto `ℓ²`, and for `u = a ⊕ x`
> `‖Φ_u‖² = ‖Υa‖² + w⁻²ρ^{2d}‖x‖² ≤ max{‖Υ‖², ρ^{2d}/w²}‖u‖²`.
> (b) `Φ_{𝒮u}(z) = ρz Φ_u(z)` for every `u ∈ 𝒲`.
> (c) `⟨u, h_ζ⟩ = w ζ^{-d} Φ_u(ζ/ρ)` for `u ∈ 𝒲` and `0 < |ζ| < ρ`.
> (d) `E_0^⊥ = {u ∈ 𝒲 : Φ_u = ΘG for some G ∈ ℓ²}`, and `E_0^⊥` is invariant under `𝒮`.

and in the proofs of Lemma 6.1(b) and Proposition 6.2(c)

> (6.13)  `Υ(ta)(z) = ρz Υa(z) - ⟨a, e_*⟩ρ^d z^d`.
> (6.14)  `𝒮^j ȷa = t^j a ⊕ w(⟨t^{j-1}a, e_*⟩, ρ⟨t^{j-2}a, e_*⟩, …, ρ^{j-1}⟨a, e_*⟩, 0, 0, …)`.

**Lean.**
* `B.Υ : K ≃L[ℂ] EuclideanSpace ℂ (Fin d)`; the polynomials of degree less than `d` are given by
  their coefficients. `‖Υ‖` and `‖Υ⁻¹‖` are the operator norms of `B.Υ` and `B.Υ.symm`. `B.Υseq a` is
  `Υa` as an element of `ℓ²`. The coefficients are `Υ_apply`.
* `B.Φ w : 𝒲 →L[ℂ] ℓ²` is `u ↦ Φ_u`, and `𝔐.Φ` is the same for the weight of a model.
* Lemma 6.1(a): `CVBlock.Φ_bijective`, `CVBlock.norm_Φ_sq`, `CVBlock.norm_Φ_sq_le`.
* Lemma 6.1(b): `CVBlock.Φ_S`. Multiplication by `z` is `Sh`, the paper's `U`.
* Lemma 6.1(c): `CVBlock.inner_h`. The value `F(a)` is `⟪kvec a, F⟫_ℂ` (`hasSum_inner_kvec`).
* Lemma 6.1(d): `Model.mem_orthogonal_iff_exists`, `Model.S_mem_orthogonal`;
  `Model.exists_of_mem_orthogonal` has also `‖G‖ = ‖Φ_u‖`, from (6.5). `ΘG` is `blaschkeProd 𝔐.z Sh G`.
* (6.13): `CVBlock.Υseq_t`. (6.14): `CVBlock.S_pow_inK`.
* `𝔐.ϑ`, `𝔐.Δ`, `B.CΥ`, `B.ς p`; (6.10) is `Model.ϑ_pos`, `Model.ϑ_le`.

**Where the route differs from the paper's** (`DEVIATIONS.md`, IH4.3). The paper computes both sides of
(b) and of (c), with (6.13) for (b). Lean uses the identity in the quotation above,

  `𝒮^d u = 0 ⊕ wΦ_u`   for every `u ∈ 𝒲`   (`CVBlock.S_pow_d`),

which is (6.14) for `j = d` and `𝒮^d(0 ⊕ x) = 0 ⊕ ρ^d U^d x`. Then (b) is `𝒮^d(𝒮u) = 𝒮(𝒮^d u)`, and (c)
is `ζ^d⟨u, h_ζ⟩ = ⟨𝒮^d u, h_ζ⟩ = wΦ_u(ζ/ρ)`. (6.13) is not needed here; it is proved for Theorem 6.3(a).
-/

open Polynomial ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul Complex.coe_smul

/-! ### Polynomials of degree less than `n` as sequences, and powers of the shift -/

/-- A polynomial of degree less than `n`, given by its coefficients `v ∈ ℂⁿ`, as an element of `ℓ²`. -/
def polyIncl (n : ℕ) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] L2 :=
  (lpExtend (fun i : Fin n => (i : ℕ)) Fin.val_injective).comp
    (lpPiLpₗᵢ (fun _ : Fin n => ℂ) ℂ).symm.toLinearIsometry

theorem polyIncl_apply_of_lt {n m : ℕ} (v : EuclideanSpace ℂ (Fin n)) (hm : m < n) :
    polyIncl n v m = v ⟨m, hm⟩ :=
  lpExtend_apply (fun i : Fin n => (i : ℕ)) Fin.val_injective _ ⟨m, hm⟩

theorem polyIncl_apply_of_le {n m : ℕ} (v : EuclideanSpace ℂ (Fin n)) (hm : n ≤ m) :
    polyIncl n v m = 0 :=
  lpExtend_apply_of_not _ Fin.val_injective _ fun i h => by have := i.2; omega

theorem Sh_pow_apply_of_lt {n m : ℕ} (F : L2) (hm : m < n) : (Sh ^ n) F m = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases m with
    | zero => simp
    | succ m => rw [Sh_apply_succ]; exact ih (by omega)

theorem Sh_pow_apply_add (n m : ℕ) (F : L2) : (Sh ^ n) F (n + m) = F m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, Nat.succ_add, Sh_apply_succ, ih]

theorem norm_Sh_pow_apply (n : ℕ) (F : L2) : ‖(Sh ^ n) F‖ = ‖F‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, norm_Sh_apply, ih]

/-- Polynomials of degree less than `n` are orthogonal to `z^n ℓ²`. -/
theorem inner_polyIncl_Sh_pow {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (F : L2) :
    ⟪polyIncl n v, (Sh ^ n) F⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (polyIncl n v) ((Sh ^ n) F)).unique ?_
  convert hasSum_zero (α := ℂ) (β := ℕ) using 2 with m
  rcases lt_or_ge m n with hm | hm
  · rw [Sh_pow_apply_of_lt F hm, inner_zero_right]
  · rw [polyIncl_apply_of_le v hm, inner_zero_left]

theorem norm_sq_polyIncl_add {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (c : ℂ) (F : L2) :
    ‖polyIncl n v + c • (Sh ^ n) F‖ ^ 2 = ‖v‖ ^ 2 + ‖c‖ ^ 2 * ‖F‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, inner_polyIncl_Sh_pow, mul_zero, LinearIsometry.norm_map,
    norm_smul, norm_Sh_pow_apply, mul_pow]
  simp

/-- Every `F ∈ ℓ²` is the sum of a polynomial of degree less than `n` and of an element of `z^n ℓ²`. -/
theorem exists_polyIncl_add (n : ℕ) (F : L2) :
    ∃ (v : EuclideanSpace ℂ (Fin n)) (G : L2), F = polyIncl n v + (Sh ^ n) G := by
  have hadj (G : L2) (k m : ℕ) : (adjoint Sh ^ k) G m = G (k + m) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, adjoint_Sh_apply, ih, show k + (m + 1) = k + 1 + m by omega]
  refine ⟨WithLp.toLp 2 fun i => F i, (adjoint Sh ^ n) F, ?_⟩
  ext m
  rw [lp_add_apply]
  rcases lt_or_ge m n with hm | hm
  · rw [polyIncl_apply_of_lt _ hm, Sh_pow_apply_of_lt _ hm, add_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [polyIncl_apply_of_le _ hm, Sh_pow_apply_add, hadj, zero_add]

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (B : CVBlock K)

/-! ### The map `Υ` -/

/-- `(ρ^i ⟨t^{n-1-i}a, e_*⟩)_{i<n}`, the coefficients of `Σ_{i<n} ⟨t^i a, e_*⟩(ρz)^{n-1-i}`. For
`n = d` this is `Υa`; the other `n` occur in the powers of `𝒮`, `eq:cv-Spowers` (6.14). -/
def coef (n : ℕ) : K →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i : Fin n =>
        (B.ρ : ℂ) ^ (i : ℕ) * ⟪B.es, (B.t ^ (n - 1 - i)) a⟫_ℂ
      map_add' := fun a b => by ext i; simp [mul_add]
      map_smul' := fun c a => by ext i; simp [mul_left_comm] }

theorem coef_apply (n : ℕ) (a : K) (i : Fin n) :
    B.coef n a i = (B.ρ : ℂ) ^ (i : ℕ) * ⟪B.es, (B.t ^ (n - 1 - i)) a⟫_ℂ := rfl

/-- The polynomial with the coefficients `coef n a`, as an element of `ℓ²`. -/
def coefSeq (n : ℕ) : K →L[ℂ] L2 := (polyIncl n).toContinuousLinearMap ∘L B.coef n

theorem coefSeq_apply_of_lt {n m : ℕ} (a : K) (hm : m < n) :
    B.coefSeq n a m = (B.ρ : ℂ) ^ m * ⟪B.es, (B.t ^ (n - 1 - m)) a⟫_ℂ :=
  polyIncl_apply_of_lt _ hm

theorem coefSeq_apply_of_le {n m : ℕ} (a : K) (hm : n ≤ m) : B.coefSeq n a m = 0 :=
  polyIncl_apply_of_le _ hm

/-- The polynomial for `n + 1` is `⟨t^n a, e_*⟩ + ρz ·` the polynomial for `n`. -/
theorem coefSeq_succ (n : ℕ) (a : K) :
    B.coefSeq (n + 1) a = ⟪B.es, (B.t ^ n) a⟫_ℂ • e0 + (B.ρ : ℂ) • Sh (B.coefSeq n a) := by
  ext m
  rw [lp_add_apply, lp_smul_apply, lp_smul_apply]
  cases m with
  | zero => rw [B.coefSeq_apply_of_lt a n.succ_pos]; simp
  | succ m =>
    rw [e0_apply_succ, Sh_apply_succ, mul_zero, zero_add]
    rcases lt_or_ge m n with hm | hm
    · rw [B.coefSeq_apply_of_lt a hm, B.coefSeq_apply_of_lt a (Nat.succ_lt_succ hm), pow_succ',
        mul_assoc, show n + 1 - 1 - (m + 1) = n - 1 - m by omega]
    · rw [B.coefSeq_apply_of_le a hm, B.coefSeq_apply_of_le a (Nat.succ_le_succ hm), mul_zero]

/-- The same polynomial, split at its top coefficient. -/
theorem coefSeq_succ' (n : ℕ) (a : K) :
    B.coefSeq (n + 1) a =
      B.coefSeq n (B.t a) + (⟪B.es, a⟫_ℂ * (B.ρ : ℂ) ^ n) • (Sh ^ n) e0 := by
  ext m
  rw [lp_add_apply, lp_smul_apply]
  rcases lt_trichotomy m n with hm | rfl | hm
  · rw [B.coefSeq_apply_of_lt _ hm, B.coefSeq_apply_of_lt _ (hm.trans n.lt_succ_self),
      Sh_pow_apply_of_lt _ hm, mul_zero, add_zero, ← clm_mul_apply, ← pow_succ,
      show n - 1 - m + 1 = n + 1 - 1 - m by omega]
  · rw [B.coefSeq_apply_of_le _ le_rfl, B.coefSeq_apply_of_lt _ m.lt_succ_self]
    have := Sh_pow_apply_add m 0 e0
    rw [add_zero, e0_apply_zero] at this
    rw [this]; simp [mul_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [B.coefSeq_apply_of_le _ hm.le, B.coefSeq_apply_of_le _ (Nat.succ_le_of_lt hm), add_assoc,
      Sh_pow_apply_add, e0_apply_succ, mul_zero, add_zero]

theorem coef_d_injective : Function.Injective (B.coef B.d) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => B.eq_zero_of_inner_es fun i hi => ?_
  have h := congrArg (fun v : EuclideanSpace ℂ (Fin B.d) => v ⟨B.d - 1 - i, by omega⟩) ha
  have hρ : (B.ρ : ℂ) ≠ 0 := by exact_mod_cast B.ρ_pos.ne'
  simp only [coef_apply] at h
  rw [show B.d - 1 - (B.d - 1 - i) = i by omega] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hρ)

/-- **`Υ`**, `eq:cv-Phi` (6.11): `Υa(z) = Σ_{i<d} ⟨t^i a, e_*⟩(ρz)^{d-1-i}`. It is a bijection of `K` onto
the space of polynomials of degree less than `d` with the norm of `ℓ²`, that is, onto `ℂ^d`. -/
def Υ : K ≃L[ℂ] EuclideanSpace ℂ (Fin B.d) :=
  (LinearEquiv.ofBijective (B.coef B.d).toLinearMap ⟨B.coef_d_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [B.isBlock.2.1, finrank_euclideanSpace_fin])).1
      B.coef_d_injective⟩).toContinuousLinearEquiv

/-- The coefficient of `z^i` in `Υa` is `ρ^i ⟨t^{d-1-i}a, e_*⟩`. -/
theorem Υ_apply (a : K) (i : Fin B.d) :
    B.Υ a i = (B.ρ : ℂ) ^ (i : ℕ) * ⟪B.es, (B.t ^ (B.d - 1 - i)) a⟫_ℂ := rfl

/-- `Υa` as an element of `ℓ²`. -/
def Υseq : K →L[ℂ] L2 := B.coefSeq B.d

theorem Υseq_eq (a : K) : B.Υseq a = polyIncl B.d (B.Υ a) := rfl

theorem norm_Υseq (a : K) : ‖B.Υseq a‖ = ‖B.Υ a‖ :=
  (polyIncl B.d).norm_map (B.Υ a)

theorem Υseq_apply_of_lt {m : ℕ} (a : K) (hm : m < B.d) : B.Υseq a m = B.Υ a ⟨m, hm⟩ :=
  polyIncl_apply_of_lt _ hm

theorem Υseq_apply_of_le {m : ℕ} (a : K) (hm : B.d ≤ m) : B.Υseq a m = 0 :=
  B.coefSeq_apply_of_le a hm

/-- **`eq:cv-Upsilont` (6.13)**: `Υ(ta)(z) = ρz Υa(z) - ⟨a, e_*⟩ρ^d z^d`. -/
theorem Υseq_t (a : K) :
    B.Υseq (B.t a) =
      (B.ρ : ℂ) • Sh (B.Υseq a) - (⟪B.es, a⟫_ℂ * (B.ρ : ℂ) ^ B.d) • (Sh ^ B.d) e0 := by
  have h1 := B.coefSeq_succ' B.d a
  rw [B.coefSeq_succ, B.t_pow_apply_eq_zero le_rfl, inner_zero_right, zero_smul, zero_add] at h1
  exact eq_sub_of_add_eq h1.symm

/-! ### The powers of `𝒮` -/

variable (w : ℝ)

/-- **`eq:cv-Spowers` (6.14)**:
`𝒮^j ȷa = t^j a ⊕ w(⟨t^{j-1}a, e_*⟩, ρ⟨t^{j-2}a, e_*⟩, …, ρ^{j-1}⟨a, e_*⟩, 0, 0, …)`. -/
theorem S_pow_inK (j : ℕ) (a : K) :
    (B.S w ^ j) (inK a) = inK ((B.t ^ j) a) + inL ((w : ℂ) • B.coefSeq j a) := by
  induction j with
  | zero =>
    have : B.coefSeq 0 a = 0 := by ext m; exact B.coefSeq_apply_of_le a m.zero_le
    simp [this]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, S_inL, B.coefSeq_succ, pow_succ', clm_mul_apply]
    apply wspace_ext
    · simp
    · simp only [WithLp.add_snd, WithLp.smul_snd, S_snd, inK_fst, inK_snd, inL_snd, map_zero,
        smul_zero, add_zero, zero_add, map_smul, smul_add, mul_smul]
      rw [smul_comm (B.ρ : ℂ)]

omit [FiniteDimensional ℂ K] in
theorem S_pow_inL (j : ℕ) (x : L2) :
    (B.S w ^ j) (inL x) = inL (((B.ρ : ℂ) ^ j) • (Sh ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, S_inL, map_smul Sh, smul_smul, pow_succ' Sh,
      mul_apply_eq_comp, pow_succ']

/-! ### The map `u ↦ Φ_u` -/

/-- **`eq:cv-Phi` (6.11)**: `Φ_u(z) = Υa(z) + w⁻¹ρ^d z^d Σ_j x_j z^j` for `u = a ⊕ x`, as an element
of `ℓ²`. -/
def Φ : WSpace K →L[ℂ] L2 :=
  B.Υseq ∘L WithLp.fstL 2 ℂ K L2 +
    ((w : ℂ)⁻¹ * (B.ρ : ℂ) ^ B.d) • (Sh ^ B.d) ∘L WithLp.sndL 2 ℂ K L2

theorem Φ_apply (u : WSpace K) :
    B.Φ w u = B.Υseq u.fst + ((w : ℂ)⁻¹ * (B.ρ : ℂ) ^ B.d) • (Sh ^ B.d) u.snd := rfl

/-- The coefficients of `Φ_u` with index `j < d` are those of `Υa`. -/
theorem Φ_apply_of_lt {j : ℕ} (u : WSpace K) (hj : j < B.d) : B.Φ w u j = B.Υ u.fst ⟨j, hj⟩ := by
  rw [Φ_apply, lp_add_apply, lp_smul_apply, Sh_pow_apply_of_lt _ hj, mul_zero, add_zero,
    B.Υseq_apply_of_lt _ hj]

/-- The coefficient of `Φ_u` with index `d + j` is `w⁻¹ρ^d x_j`. -/
theorem Φ_apply_add (u : WSpace K) (j : ℕ) :
    B.Φ w u (B.d + j) = (w : ℂ)⁻¹ * (B.ρ : ℂ) ^ B.d * u.snd j := by
  rw [Φ_apply, lp_add_apply, lp_smul_apply, Sh_pow_apply_add,
    B.Υseq_apply_of_le _ (Nat.le_add_right _ _), zero_add]

theorem Φ_inK (a : K) : B.Φ w (inK a) = B.Υseq a := by simp [Φ_apply]

variable {w}

/-- **`𝒮^d u = 0 ⊕ wΦ_u`.** So `Φ_u` is, up to the factor `w`, the second component of `𝒮^d u`. This is
`eq:cv-Spowers` (6.14) for `j = d`; it gives Lemma 6.1(b) and (c) at once. -/
theorem S_pow_d (hw : w ≠ 0) (u : WSpace K) : (B.S w ^ B.d) u = inL ((w : ℂ) • B.Φ w u) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  conv_lhs => rw [eq_inK_add_inL u, map_add, S_pow_inK, S_pow_inL, B.t_pow_d, zero_apply, map_zero,
    zero_add, ← map_add]
  rw [Φ_apply, smul_add, smul_smul, mul_inv_cancel_left₀ hw']
  rfl

/-! ### Lemma 6.1(a) -/

/-- **Lemma 6.1(a)**, the equality: `‖Φ_u‖² = ‖Υa‖² + w⁻²ρ^{2d}‖x‖²`. -/
theorem norm_Φ_sq (u : WSpace K) :
    ‖B.Φ w u‖ ^ 2 = ‖B.Υ u.fst‖ ^ 2 + (w ^ 2)⁻¹ * B.ρ ^ (2 * B.d) * ‖u.snd‖ ^ 2 := by
  rw [Φ_apply, Υseq_eq, norm_sq_polyIncl_add]
  congr 2
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, mul_pow, inv_pow,
    Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg B.ρ_pos.le, ← pow_mul, mul_comm B.d]

/-- **Lemma 6.1(a)**, the inequality: `‖Φ_u‖² ≤ max{‖Υ‖², ρ^{2d}/w²}‖u‖²`. -/
theorem norm_Φ_sq_le (u : WSpace K) :
    ‖B.Φ w u‖ ^ 2 ≤
      max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / w ^ 2) *
        ‖u‖ ^ 2 := by
  rw [norm_Φ_sq, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  gcongr ?_ + ?_
  · calc ‖B.Υ u.fst‖ ^ 2
        ≤ (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ * ‖u.fst‖) ^ 2 := by
          gcongr
          exact (B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d)).le_opNorm _
      _ ≤ _ := by rw [mul_pow]; gcongr; exact le_max_left _ _
  · rw [inv_mul_eq_div]; gcongr; exact le_max_right _ _

/-- **Lemma 6.1(a)**: `u ↦ Φ_u` is a bijection of `𝒲` onto `ℓ²`. -/
theorem Φ_bijective (hw : w ≠ 0) : Function.Bijective (B.Φ w) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hρ : (B.ρ : ℂ) ^ B.d ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.ρ_pos.ne')
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h := B.norm_Φ_sq (w := w) u
    rw [hu, norm_zero, zero_pow two_ne_zero] at h
    have hρ' := B.ρ_pos
    have h1 : 0 ≤ (w ^ 2)⁻¹ * B.ρ ^ (2 * B.d) * ‖u.snd‖ ^ 2 := by positivity
    have h2 : ‖B.Υ u.fst‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖B.Υ u.fst‖]
    have h3 : (w ^ 2)⁻¹ * B.ρ ^ (2 * B.d) * ‖u.snd‖ ^ 2 = 0 := by linarith
    apply wspace_ext
    · exact B.Υ.map_eq_zero_iff.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    · have h4 : (w ^ 2)⁻¹ * B.ρ ^ (2 * B.d) ≠ 0 := by positivity
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left h4))
  · intro F
    obtain ⟨v, G, rfl⟩ := exists_polyIncl_add B.d F
    refine ⟨WithLp.toLp 2 (B.Υ.symm v, ((w : ℂ)⁻¹ * (B.ρ : ℂ) ^ B.d)⁻¹ • G), ?_⟩
    rw [Φ_apply, toLp_fst, toLp_snd, Υseq_eq, B.Υ.apply_symm_apply, map_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hw') hρ), one_smul]

/-! ### Lemma 6.1(b), (c) -/

/-- **Lemma 6.1(b)**: `Φ_{𝒮u}(z) = ρz Φ_u(z)`. -/
theorem Φ_S (hw : w ≠ 0) (u : WSpace K) : B.Φ w (B.S w u) = (B.ρ : ℂ) • Sh (B.Φ w u) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have h : (inL ((w : ℂ) • B.Φ w (B.S w u)) : WSpace K) =
      inL ((w : ℂ) • (B.ρ : ℂ) • Sh (B.Φ w u)) := by
    rw [← B.S_pow_d hw, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, B.S_pow_d hw,
      S_inL, map_smul Sh, smul_comm (B.ρ : ℂ)]
  exact smul_right_injective _ hw' (inL.injective h)

/-- **Lemma 6.1(c)**: `⟨u, h_ζ⟩ = w ζ^{-d} Φ_u(ζ/ρ)` for `0 < |ζ| < ρ`. -/
theorem inner_h (hw : w ≠ 0) {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ‖ζ‖ < B.ρ) (u : WSpace K) :
    ⟪B.h w ζ, u⟫_ℂ = w * (ζ ^ B.d)⁻¹ * ⟪kvec (ζ / B.ρ), B.Φ w u⟫_ℂ := by
  have h1 (n : ℕ) (v : WSpace K) : ⟪B.h w ζ, (B.S w ^ n) v⟫_ℂ = ζ ^ n * ⟪B.h w ζ, v⟫_ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ← adjoint_inner_left, B.adjoint_S_h w hζ0 hζ,
        inner_smul_left, ih, Complex.conj_conj, pow_succ', mul_assoc]
  have h2 := h1 B.d u
  rw [B.S_pow_d hw, wspace_inner, inL_fst, inL_snd, inner_zero_right, zero_add,
    inner_smul_right] at h2
  change (w : ℂ) * ⟪kvec (ζ / B.ρ), _⟫_ℂ = _ at h2
  rw [mul_right_comm, h2, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hζ0), one_mul]

/-! ### The constants -/

/-- `C_Υ = 2√d ‖Υ⁻¹‖ ρ max{ρ^{d-1}, ‖Υ‖}`, `eq:cv-Delta` (6.12). It depends on the block and on `ρ`
only. -/
def CΥ : ℝ :=
  2 * √B.d * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ * B.ρ *
    max (B.ρ ^ (B.d - 1)) ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖

theorem CΥ_nonneg : 0 ≤ B.CΥ := by
  have := B.ρ_pos
  unfold CΥ; positivity

omit [FiniteDimensional ℂ K] in
/-- `ς_p = Σ_{j≥1} |p_j| √j M^{j-1}`, `eq:cv-Delta` (6.12). The term with `j = 0` is `0`. -/
def ς (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖ * √j * B.M ^ (j - 1)

end CVBlock

namespace Model

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {B : CVBlock K} (𝔐 : Model B)

/-- `Φ_u`, for the weight of the model. -/
abbrev Φ : WSpace K →L[ℂ] L2 := B.Φ 𝔐.w

/-- `ϑ = Σ_{i<d} |[Θ]_i|`, `eq:cv-vartheta` (6.10). -/
def ϑ : ℝ := ∑ i ∈ Finset.range B.d, ‖theta 𝔐.z i‖

/-- `Δ = C_Υ ϑ/w`, `eq:cv-Delta` (6.12). -/
def Δ : ℝ := B.CΥ * 𝔐.ϑ / 𝔐.w

omit [FiniteDimensional ℂ K] in
/-- `eq:cv-vartheta` (6.10), the lower bound. -/
theorem ϑ_pos : 0 < 𝔐.ϑ := sum_norm_theta_pos 𝔐.norm_z_lt 𝔐.z_ne_zero B.d_pos

omit [FiniteDimensional ℂ K] in
/-- `eq:cv-vartheta` (6.10), the upper bound, if `|ζ_k| ≤ ρ₁ < ρ` for all `k`. -/
theorem ϑ_le {ρ₁ : ℝ} (h0 : 0 ≤ ρ₁) (h1 : ρ₁ < B.ρ) (hζ : ∀ k, ‖𝔐.ζ k‖ ≤ ρ₁) :
    𝔐.ϑ ≤ B.d * 2 ^ B.d * ((B.ρ + 2 * ρ₁) / (2 * B.ρ + ρ₁)) ^ 𝔐.L :=
  sum_norm_theta_le h0 h1 (fun k => by
    rw [z, norm_div, Complex.norm_real, Real.norm_of_nonneg B.ρ_pos.le]
    exact div_le_div_of_nonneg_right (hζ k) B.ρ_pos.le) B.d

theorem Δ_nonneg : 0 ≤ 𝔐.Δ :=
  div_nonneg (mul_nonneg B.CΥ_nonneg 𝔐.ϑ_pos.le) 𝔐.w_pos.le

/-! ### Lemma 6.1(d) -/

/-- `u - P_{E₀}u ⊥ E₀`. -/
theorem sub_P_mem_orthogonal (u : WSpace K) : u - 𝔐.P u ∈ 𝔐.E₀ᗮ :=
  𝔐.E₀.sub_starProjection_mem_orthogonal u

/-- `u ⊥ E₀` if and only if `Φ_u` vanishes at `z_1, …, z_L`. -/
theorem mem_orthogonal_iff_kvec {u : WSpace K} :
    u ∈ 𝔐.E₀ᗮ ↔ ∀ k, ⟪kvec (𝔐.z k), 𝔐.Φ u⟫_ℂ = 0 := by
  have hw : (𝔐.w : ℂ) ≠ 0 := by exact_mod_cast 𝔐.w_pos.ne'
  rw [mem_orthogonal_iff]
  refine forall_congr' fun k => ?_
  rw [hk, B.inner_h 𝔐.w_pos.ne' (𝔐.ζ_ne_zero k) (𝔐.norm_ζ_lt k), mul_eq_zero,
    or_iff_right (mul_ne_zero hw (inv_ne_zero (pow_ne_zero _ (𝔐.ζ_ne_zero k))))]
  rfl

/-- **Lemma 6.1(d)**, with the norm of the quotient from `eq:cv-division` (6.5):
if `u ⊥ E₀`, then `Φ_u = ΘG` with `‖G‖ = ‖Φ_u‖`. -/
theorem exists_of_mem_orthogonal {u : WSpace K} (hu : u ∈ 𝔐.E₀ᗮ) :
    ∃ G : L2, 𝔐.Φ u = blaschkeProd 𝔐.z Sh G ∧ ‖G‖ = ‖𝔐.Φ u‖ :=
  (forall_inner_kvec_eq_zero_iff 𝔐.norm_z_lt 𝔐.z_inj _).1 (𝔐.mem_orthogonal_iff_kvec.1 hu)

/-- **Lemma 6.1(d)**: `E₀^⊥ = {u ∈ 𝒲 : Φ_u = ΘG for some G ∈ ℓ²}`. -/
theorem mem_orthogonal_iff_exists {u : WSpace K} :
    u ∈ 𝔐.E₀ᗮ ↔ ∃ G : L2, 𝔐.Φ u = blaschkeProd 𝔐.z Sh G := by
  refine ⟨fun hu => (𝔐.exists_of_mem_orthogonal hu).imp fun _ h => h.1, ?_⟩
  rintro ⟨G, hG⟩
  refine 𝔐.mem_orthogonal_iff_kvec.2
    ((forall_inner_kvec_eq_zero_iff 𝔐.norm_z_lt 𝔐.z_inj _).2 ⟨G, hG, ?_⟩)
  rw [hG, norm_blaschkeProd_apply 𝔐.norm_z_lt norm_Sh_apply]

/-- **Lemma 6.1(d)**, second part: `E₀^⊥` is invariant under `𝒮`. -/
theorem S_mem_orthogonal {u : WSpace K} (hu : u ∈ 𝔐.E₀ᗮ) : 𝔐.S u ∈ 𝔐.E₀ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [← adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ u).1 hu _ (𝔐.adjoint_S_mem hv)

end Model

end InvSubset
