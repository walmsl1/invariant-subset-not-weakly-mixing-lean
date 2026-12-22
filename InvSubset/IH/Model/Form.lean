import InvSubset.Blocks.MatrixNorm
import InvSubset.IH.Model.Compression
import InvSubset.IH.Shift.Pairing
import InvSubset.IH.Util.NearIsometry

/-!
# The form on the model (Theorem 6.3)

Paper labels: `subsec:cv-form` (Section 6.2), `thm:cv-modelform` (Theorem 6.3),
 `lem:hankel` (Lemma 2.3), `lem:cv-Phi` (Lemma 6.1), `prop:cv-model` (Proposition 6.2),
 `cor:cv-model` (Corollary 6.5), `eq:cv-coeff` (6.3), `eq:cv-pairing` (6.6),
 `eq:cv-pairingbound` (6.7), `eq:cv-vartheta` (6.10), `eq:cv-Delta` (6.12), `eq:cv-Upsilont` (6.13).

Paper (`sec_conversion.tex`), Section 6.2:

> Let `β_K` be a bilinear form on `K` which is balanced for `t`. [...]
>
> **Theorem 6.3.**
> (a) There are unique numbers `ψ'_0, …, ψ'_{d-1}` such that
> `β_K(a,b) = Σ_{j<d} ψ'_j [Υa·Υb]_j` `(a, b ∈ K)`,
> and `‖ψ'‖_∞ := max_{j<d} |ψ'_j| ≤ ‖Υ⁻¹‖²‖β_K‖`.
> (b) For `F, G ∈ ℓ²` let
> `ℒ(F,G) = Σ_{j<d} ψ'_j ([FG]_j - Σ_{i≤j} [Θ]_{j-i} ⟨FG, z^iΘ⟩)`,
> with the numbers `⟨FG, z^iΘ⟩` of (6.6). Then `ℒ` is a bounded symmetric bilinear form on `ℓ²`, and
> `ℒ(zF,G) = ℒ(F,zG)` and `ℒ(ΘF,G) = 0` for all `F, G ∈ ℓ²`. The bilinear form
> `β_𝒲(u,u') = ℒ(Φ_u, Φ_{u'})` `(u, u' ∈ 𝒲)` is bounded and balanced for `𝒮`, and
> `β_𝒲(u,u') = 0` whenever `u ∈ E_0^⊥` or `u' ∈ E_0^⊥`. Consequently the restriction `β̂` of `β_𝒲` to
> `E_0 × E_0` is balanced for `S_0`, and `‖β̂‖ = ‖β_𝒲‖`.
> (c) For `u = a ⊕ x` and `u' = a' ⊕ x'` in `𝒲`,
> `|β_𝒲(u,u') - β_K(a,a')| ≤ d ‖ψ'‖_∞ ϑ ‖Φ_u‖‖Φ_{u'}‖`. Hence
> `‖β̂‖ ≤ ‖β_K‖ + d ‖ψ'‖_∞ ϑ max{‖Υ‖², ρ^{2d}/w²}` and, for all `a, b ∈ K`,
> `|β̂(A_0a, A_0b) - β_K(a,b)| ≤ d ‖ψ'‖_∞ ‖Υ‖² ϑ ‖a‖‖b‖`.
> (d) If `Δ ≤ 1/2`, then `Ĵ = A_0(A_0^*A_0)^{-1/2}` is an isometry of `K` into `E_0` with
> `‖Ĵ - A_0‖ ≤ Δ²` and `‖Ĵ - ȷ‖ ≤ 2Δ`, and for all `a, b ∈ K`
> `|β̂(Ĵa, Ĵb) - β_K(a,b)| ≤ (d ‖ψ'‖_∞ ‖Υ‖² ϑ + 2Δ²‖β̂‖)‖a‖‖b‖`.

**Lean.** `β_K` is `βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ`, with the hypothesis `IsBalanced βK B.t` where it is used.
* `B.ψ' βK : Fin d → ℂ` is `(ψ'_j)`, so its norm is `‖ψ'‖_∞`. `[Υa·Υb]_j` is
  `cauchyCoeff (B.Υseq a) (B.Υseq b) j`. (a): `CVBlock.existsUnique_ψ'`, `CVBlock.norm_ψ'_le`; the formula
  alone is `CVBlock.apply_eq_sum_ψ'`.
* `𝔐.𝓛 ψ` is `ℒ`, for any numbers `ψ`; `zF` is `Sh F` and `ΘF` is `blaschkeProd 𝔐.z Sh F`. (b), first part:
  `Model.norm_𝓛_le`, `Model.𝓛_comm`, `Model.𝓛_Sh_left`, `Model.𝓛_blaschkeProd_left`.
* `𝔐.βW βK` is `β_𝒲`, and `𝔐.βhat βK` is `β̂`. They are definitions in terms of the model and `β_K`. (b), second
  part: `Model.norm_βW_le`, `Model.βW_isBalanced`, `Model.βW_eq_zero_left`, `Model.βW_eq_zero_right`,
  `Model.βhat_isBalanced`, `Model.formNorm_βhat_le_iff`.
* (c): `Model.norm_βW_sub_le`, `Model.formNorm_βhat_le`, `Model.norm_βhat_A₀_sub_le`.
* (d): `Model.exists_isometry`. `‖Ĵ - ȷ‖` is the norm in `B(K, 𝒲)`, in the form in which
  `Model.norm_aeval_S₀_apply_le` (Proposition 6.2(d)) asks for it. `Model.norm_βhat_isometry_sub_le` is the last
  estimate for any isometry `J` with `‖J - A_0‖ ≤ Δ²`.

**Where Lean differs from the paper** (`DEVIATIONS.md`, IH5.1 to IH5.4).
* (a) is proved with powers of `t`, as in Lemma 2.3(a): with `e' = Υ⁻¹(1)`, (6.13) gives
  `t^j e' = ρ^j Υ⁻¹(z^j)` for `j < d`, so `β_K(Υ⁻¹(z^i), Υ⁻¹(z^k)) = ρ^{-i-k}β_K(e', t^{i+k}e')`. The paper
  repeats the argument in `ℂ[z]/(z^d)`.
* `‖β_𝒲‖` is not defined, since `𝒲` has infinite dimension and `formNorm` is for finite dimension;
  "`‖β̂‖ = ‖β_𝒲‖`" says that the two forms have the same bounds.
* In (d), `‖A_0^*A_0 - I‖ ≤ Δ²` is proved directly from
  `⟨(I - A_0^*A_0)a, b⟩ = ⟨P_{E_0^⊥}ȷa, P_{E_0^⊥}ȷb⟩`, and `Ĵ` is given by an existence statement.
-/

open ContinuousLinearMap Module
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul Complex.coe_smul

/-! ### The coefficients `[FG]_j` as bilinear forms on `ℓ²` -/

/-- `(F, G) ↦ [FG]_j`, `eq:cv-coeff` (6.3), as a bilinear form on `ℓ²`. -/
def cauchyForm (j : ℕ) : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun F G => cauchyCoeff F G j)
    (fun F F' G => by
      simp only [cauchyCoeff, lp_add_apply, add_mul, Finset.sum_add_distrib])
    (fun c F G => by
      simp only [cauchyCoeff, lp_smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun F G G' => by
      simp only [cauchyCoeff, lp_add_apply, mul_add, Finset.sum_add_distrib])
    (fun c F G => by
      simp only [cauchyCoeff, lp_smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])

@[simp] theorem cauchyForm_apply (j : ℕ) (F G : L2) : cauchyForm j F G = cauchyCoeff F G j := rfl

/-- `[FG]_j` involves only the coefficients of `F` and `G` with index at most `j`. -/
theorem cauchyCoeff_congr {F F' G G' : ℕ → ℂ} {j : ℕ} (hF : ∀ i ≤ j, F i = F' i)
    (hG : ∀ i ≤ j, G i = G' i) : cauchyCoeff F G j = cauchyCoeff F' G' j :=
  Finset.sum_congr rfl fun i hi => by
    have : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hF i this, hG (j - i) (Nat.sub_le _ _)]

/-- `[z^i z^k]_m = 1` if `m = i + k`, and `0` otherwise. -/
theorem cauchyCoeff_of_monomials {F G : ℕ → ℂ} {i k : ℕ} (hF : ∀ m, F m = if m = i then 1 else 0)
    (hG : ∀ m, G m = if m = k then 1 else 0) (m : ℕ) :
    cauchyCoeff F G m = if m = i + k then 1 else 0 := by
  simp only [cauchyCoeff, hF, hG, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs <;> first | rfl | omega

namespace CVBlock

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  (B : CVBlock K)

/-! ### Theorem 6.3(a) -/

/-- `Υ⁻¹(z^j)`, for `j < d`. The vector `Υ⁻¹(1)` is cyclic for `t`, see `t_pow_Υinv_zero`. -/
def Υinv (j : Fin B.d) : K := B.Υ.symm (EuclideanSpace.single j 1)

theorem Υseq_Υinv (j : Fin B.d) (m : ℕ) : B.Υseq (B.Υinv j) m = if m = j then 1 else 0 := by
  rcases lt_or_ge m B.d with hm | hm
  · rw [B.Υseq_apply_of_lt _ hm, Υinv, B.Υ.apply_symm_apply, PiLp.single_apply]
    simp only [Fin.ext_iff]
  · rw [B.Υseq_apply_of_le _ hm, ite_eq_right (by have := j.2; omega)]

theorem norm_Υinv_le (j : Fin B.d) :
    ‖B.Υinv j‖ ≤ ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ := by
  have := (B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K).le_opNorm (EuclideanSpace.single j 1)
  simpa [Υinv] using this

/-- The vectors `Υ⁻¹(z^j)`, `j < d`, are a basis of `K`. -/
def Υbasis : Basis (Fin B.d) ℂ K :=
  (EuclideanSpace.basisFun (Fin B.d) ℂ).toBasis.map B.Υ.symm.toLinearEquiv

@[simp] theorem Υbasis_apply (j : Fin B.d) : B.Υbasis j = B.Υinv j := by
  simp [Υbasis, Υinv]

/-- `Υ` is injective on sequences. -/
theorem Υseq_injective : Function.Injective B.Υseq := fun _ _ h =>
  B.Υ.injective ((polyIncl B.d).injective h)

/-- `t^j Υ⁻¹(1) = ρ^j Υ⁻¹(z^j)` for `j < d`, from `eq:cv-Upsilont` (6.13). In particular `Υ⁻¹(1)` is
cyclic for `t`. -/
theorem t_pow_Υinv_zero {j : ℕ} (hj : j < B.d) :
    (B.t ^ j) (B.Υinv ⟨0, B.d_pos⟩) = (B.ρ : ℂ) ^ j • B.Υinv ⟨j, hj⟩ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', clm_mul_apply, ih (by omega), map_smul, pow_succ, mul_smul]
    congr 1
    apply B.Υseq_injective
    ext m
    rw [map_smul, lp_smul_apply, Υseq_Υinv]
    rcases lt_or_ge m B.d with hm | hm
    · rw [Υseq_t, lp_sub_apply, lp_smul_apply, lp_smul_apply, Sh_pow_apply_of_lt _ hm, mul_zero,
        sub_zero]
      cases m with
      | zero => simp
      | succ m => rw [Sh_apply_succ, Υseq_Υinv]; simp
    · rw [B.Υseq_apply_of_le _ hm, ite_eq_right (by simp; omega), mul_zero]

/-- The numbers `ψ'_j` of **Theorem 6.3(a)**, `ψ'_j = β_K(Υ⁻¹(1), Υ⁻¹(z^j))` for `j < d`. The norm
`‖ψ'‖` of `Fin d → ℂ` is the paper's `‖ψ'‖_∞ = max_{j<d} |ψ'_j|`. -/
def ψ' (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (j : Fin B.d) : ℂ := βK (B.Υinv ⟨0, B.d_pos⟩) (B.Υinv j)

variable {βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ}

/-- `ψ'_j = ρ^{-j} β_K(e', t^j e')` with `e' = Υ⁻¹(1)`: up to the factors `ρ^{-j}`, `ψ'` is the symbol of
`β_K` for the block `(K, t, e')`, in the sense of Lemma 2.3. -/
theorem ψ'_eq_symbolOf (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (j : Fin B.d) :
    B.ψ' βK j = ((B.ρ : ℂ) ^ (j : ℕ))⁻¹ * symbolOf βK B.t (B.Υinv ⟨0, B.d_pos⟩) j := by
  have hρ : (B.ρ : ℂ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.ρ_pos.ne')
  rw [symbolOf, B.t_pow_Υinv_zero j.2, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hρ]
  rfl

theorem Υinv_eq (i : Fin B.d) :
    B.Υinv i = ((B.ρ : ℂ) ^ (i : ℕ))⁻¹ • (B.t ^ (i : ℕ)) (B.Υinv ⟨0, B.d_pos⟩) := by
  have hρ : (B.ρ : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast B.ρ_pos.ne')
  rw [B.t_pow_Υinv_zero i.2, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- `β_K(Υ⁻¹(z^i), Υ⁻¹(z^k)) = ψ'_{i+k}`, and `0` if `i + k ≥ d`. -/
theorem apply_Υinv_Υinv (hβ : IsBalanced βK B.t) (i k : Fin B.d) :
    βK (B.Υinv i) (B.Υinv k) =
      if h : (i : ℕ) + k < B.d then B.ψ' βK ⟨i + k, h⟩ else 0 := by
  rw [B.Υinv_eq i, B.Υinv_eq k, map_smul, map_smul, LinearMap.smul_apply, hβ.apply_pow_pow]
  split_ifs with h
  · rw [ψ'_eq_symbolOf, symbolOf, smul_eq_mul, smul_eq_mul]
    simp only [pow_add (B.ρ : ℂ), mul_inv]
    ring
  · rw [B.t_pow_apply_eq_zero (not_lt.1 h), map_zero, smul_zero, smul_zero]

/-- The sum of Theorem 6.3(a) for the vectors `Υ⁻¹(z^i)`, `Υ⁻¹(z^k)`. -/
theorem sum_mul_cauchyCoeff_Υinv (ψ : Fin B.d → ℂ) (i k : Fin B.d) :
    ∑ j, ψ j * cauchyCoeff (B.Υseq (B.Υinv i)) (B.Υseq (B.Υinv k)) j =
      if h : (i : ℕ) + k < B.d then ψ ⟨i + k, h⟩ else 0 := by
  simp only [cauchyCoeff_of_monomials (B.Υseq_Υinv i) (B.Υseq_Υinv k), mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + k, h⟩ (fun j _ hj => ite_eq_right fun h' => hj (Fin.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by have := j.2; omega)

/-- **Theorem 6.3(a)**, the formula: `β_K(a,b) = Σ_{j<d} ψ'_j [Υa·Υb]_j`. -/
theorem apply_eq_sum_ψ' (hβ : IsBalanced βK B.t) (a b : K) :
    βK a b = ∑ j, B.ψ' βK j * cauchyCoeff (B.Υseq a) (B.Υseq b) j := by
  have h : βK = ∑ j, B.ψ' βK j •
      (cauchyForm j).compl₁₂ (B.Υseq : K →ₗ[ℂ] L2) (B.Υseq : K →ₗ[ℂ] L2) := by
    refine LinearMap.ext_basis B.Υbasis B.Υbasis fun i k => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
      cauchyForm_apply, smul_eq_mul, Υbasis_apply, ContinuousLinearMap.coe_coe]
    rw [B.apply_Υinv_Υinv hβ, B.sum_mul_cauchyCoeff_Υinv]
  conv_lhs => rw [h]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    cauchyForm_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]

/-- **Theorem 6.3(a)**, the uniqueness. -/
theorem eq_ψ'_of_forall {ψ : Fin B.d → ℂ}
    (h : ∀ a b, βK a b = ∑ j, ψ j * cauchyCoeff (B.Υseq a) (B.Υseq b) j) : ψ = B.ψ' βK := by
  funext j
  rw [ψ', h, B.sum_mul_cauchyCoeff_Υinv, dite_eq_left (by simp)]
  simp

/-- **Theorem 6.3(a)**: there are unique numbers `ψ'_0, …, ψ'_{d-1}` with
`β_K(a,b) = Σ_{j<d} ψ'_j [Υa·Υb]_j` for all `a, b ∈ K`. They are `B.ψ' βK`. -/
theorem existsUnique_ψ' (hβ : IsBalanced βK B.t) :
    ∃! ψ : Fin B.d → ℂ, ∀ a b, βK a b = ∑ j, ψ j * cauchyCoeff (B.Υseq a) (B.Υseq b) j :=
  ⟨B.ψ' βK, B.apply_eq_sum_ψ' hβ, fun _ h => B.eq_ψ'_of_forall h⟩

/-- **Theorem 6.3(a)**, the bound: `‖ψ'‖_∞ ≤ ‖Υ⁻¹‖²‖β_K‖`. -/
theorem norm_ψ'_le (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) :
    ‖B.ψ' βK‖ ≤ ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ ^ 2 * formNorm βK := by
  have h0 := formNorm_nonneg βK
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  calc ‖B.ψ' βK j‖ ≤ formNorm βK * ‖B.Υinv ⟨0, B.d_pos⟩‖ * ‖B.Υinv j‖ :=
        norm_apply_le_formNorm _ _ _
    _ ≤ formNorm βK * ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ *
          ‖(B.Υ.symm : EuclideanSpace ℂ (Fin B.d) →L[ℂ] K)‖ := by
        gcongr <;> exact B.norm_Υinv_le _
    _ = _ := by ring

/-- `‖Φ_u‖‖Φ_{u'}‖ ≤ max{‖Υ‖², ρ^{2d}/w²}‖u‖‖u'‖`, from Lemma 6.1(a). -/
theorem norm_Φ_mul_norm_Φ_le {w : ℝ} (u u' : WSpace K) :
    ‖B.Φ w u‖ * ‖B.Φ w u'‖ ≤
      max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / w ^ 2) *
        (‖u‖ * ‖u'‖) := by
  have h1 := B.norm_Φ_sq_le (w := w) u
  have h2 := B.norm_Φ_sq_le (w := w) u'
  set m := max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / w ^ 2)
  have hm : 0 ≤ m := (sq_nonneg _).trans (le_max_left _ _)
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (‖B.Φ w u‖ * ‖B.Φ w u'‖) ^ 2 = ‖B.Φ w u‖ ^ 2 * ‖B.Φ w u'‖ ^ 2 := by ring
    _ ≤ (m * ‖u‖ ^ 2) * (m * ‖u'‖ ^ 2) := by gcongr
    _ = _ := by ring

end CVBlock

namespace Model

/-! ### Theorem 6.3(b): the form `ℒ` on `ℓ²` -/

section FormL

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {B : CVBlock K} (𝔐 : Model B)

/-- The form `ℒ(F,G) = Σ_{j<d} ψ'_j ([FG]_j - Σ_{i≤j} [Θ]_{j-i} ⟨FG, z^iΘ⟩)` on `ℓ²` of
**Theorem 6.3(b)**, for arbitrary numbers `ψ'_j`. -/
def 𝓛 (ψ : Fin B.d → ℂ) : L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ :=
  ∑ j : Fin B.d, ψ j •
    (cauchyForm j - ∑ i ∈ Finset.range ((j : ℕ) + 1), theta 𝔐.z (j - i) • pair 𝔐.z i)

variable (ψ : Fin B.d → ℂ)

theorem 𝓛_apply (F G : L2) :
    𝔐.𝓛 ψ F G = ∑ j : Fin B.d, ψ j * (cauchyCoeff F G j -
      ∑ i ∈ Finset.range ((j : ℕ) + 1), theta 𝔐.z (j - i) * pair 𝔐.z i F G) := by
  simp [𝓛, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply]

/-- The correction term: `|Σ_{i≤j} [Θ]_{j-i}⟨FG, z^iΘ⟩| ≤ ϑ‖F‖‖G‖` for `j < d`. -/
theorem norm_sum_theta_mul_pair_le (F G : L2) (j : Fin B.d) :
    ‖∑ i ∈ Finset.range ((j : ℕ) + 1), theta 𝔐.z (j - i) * pair 𝔐.z i F G‖ ≤
      𝔐.ϑ * (‖F‖ * ‖G‖) := by
  calc _ ≤ ∑ i ∈ Finset.range ((j : ℕ) + 1), ‖theta 𝔐.z (j - i)‖ * (‖F‖ * ‖G‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]; gcongr; exact norm_pair_le 𝔐.norm_z_lt i F G
    _ = (∑ i ∈ Finset.range ((j : ℕ) + 1), ‖theta 𝔐.z i‖) * (‖F‖ * ‖G‖) := by
        rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_range_reflect (fun i => ‖theta 𝔐.z i‖) (j + 1)
    _ ≤ 𝔐.ϑ * (‖F‖ * ‖G‖) := by
        gcongr
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_of_lt j.2)) fun _ _ _ => norm_nonneg _

/-- **Theorem 6.3(b)**: `ℒ` is bounded, `|ℒ(F,G)| ≤ d‖ψ'‖_∞(1 + ϑ)‖F‖‖G‖`. -/
theorem norm_𝓛_le (F G : L2) :
    ‖𝔐.𝓛 ψ F G‖ ≤ B.d * ‖ψ‖ * (1 + 𝔐.ϑ) * ‖F‖ * ‖G‖ := by
  have hϑ := 𝔐.ϑ_pos
  rw [𝓛_apply]
  calc _ ≤ ∑ _j : Fin B.d, ‖ψ‖ * ((1 + 𝔐.ϑ) * (‖F‖ * ‖G‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        gcongr
        · exact norm_le_pi_norm ψ j
        · refine (norm_sub_le _ _).trans ?_
          rw [add_mul, one_mul]
          exact add_le_add (norm_cauchyCoeff_le F G j) (𝔐.norm_sum_theta_mul_pair_le F G j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Theorem 6.3(b)**: `ℒ` is symmetric. -/
theorem 𝓛_comm (F G : L2) : 𝔐.𝓛 ψ F G = 𝔐.𝓛 ψ G F := by
  simp only [𝓛_apply, cauchyCoeff_comm (F : ℕ → ℂ) G, pair_comm 𝔐.norm_z_lt _ F G]

/-- **Theorem 6.3(b)**: `ℒ(zF, G) = ℒ(F, zG)`. -/
theorem 𝓛_Sh_left (F G : L2) : 𝔐.𝓛 ψ (Sh F) G = 𝔐.𝓛 ψ F (Sh G) := by
  simp only [𝓛_apply, cauchyCoeff_Sh_left, pair_Sh_left 𝔐.norm_z_lt]

/-- **Theorem 6.3(b)**: `ℒ(ΘF, G) = 0`. -/
theorem 𝓛_blaschkeProd_left (F G : L2) : 𝔐.𝓛 ψ (blaschkeProd 𝔐.z Sh F) G = 0 := by
  simp only [𝓛_apply, cauchyCoeff_blaschkeProd 𝔐.norm_z_lt, pair_blaschkeProd_left 𝔐.norm_z_lt,
    sub_self, mul_zero, Finset.sum_const_zero]

end FormL

/-! ### Theorem 6.3(b): the forms `β_𝒲` and `β̂` -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {B : CVBlock K} (𝔐 : Model B) (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ)

/-- The form `β_𝒲(u,u') = ℒ(Φ_u, Φ_{u'})` on `𝒲` of **Theorem 6.3(b)**. -/
def βW : WSpace K →ₗ[ℂ] WSpace K →ₗ[ℂ] ℂ :=
  (𝔐.𝓛 (B.ψ' βK)).compl₁₂ (𝔐.Φ : WSpace K →ₗ[ℂ] L2) (𝔐.Φ : WSpace K →ₗ[ℂ] L2)

theorem βW_apply (u u' : WSpace K) : 𝔐.βW βK u u' = 𝔐.𝓛 (B.ψ' βK) (𝔐.Φ u) (𝔐.Φ u') := rfl

/-- `β̂`, the restriction of `β_𝒲` to `E_0 × E_0`, **Theorem 6.3(b)**. -/
def βhat : 𝔐.E₀ →ₗ[ℂ] 𝔐.E₀ →ₗ[ℂ] ℂ := (𝔐.βW βK).compl₁₂ 𝔐.E₀.subtype 𝔐.E₀.subtype

theorem βhat_apply (u u' : 𝔐.E₀) : 𝔐.βhat βK u u' = 𝔐.βW βK u u' := rfl

/-- **Theorem 6.3(b)**: `β_𝒲` is bounded. -/
theorem norm_βW_le (u u' : WSpace K) :
    ‖𝔐.βW βK u u'‖ ≤ B.d * ‖B.ψ' βK‖ * (1 + 𝔐.ϑ) *
      max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / 𝔐.w ^ 2) *
        ‖u‖ * ‖u'‖ := by
  have hϑ := 𝔐.ϑ_pos
  rw [βW_apply]
  refine (𝔐.norm_𝓛_le _ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (B.norm_Φ_mul_norm_Φ_le (w := 𝔐.w) u u')
    (by positivity : 0 ≤ B.d * ‖B.ψ' βK‖ * (1 + 𝔐.ϑ))
  simpa only [mul_assoc] using h

theorem βW_comm (u u' : WSpace K) : 𝔐.βW βK u u' = 𝔐.βW βK u' u := 𝔐.𝓛_comm _ _ _

/-- **Theorem 6.3(b)**: `β_𝒲` is balanced for `𝒮`. -/
theorem βW_isBalanced : IsBalanced (𝔐.βW βK) 𝔐.S := by
  intro u u'
  rw [βW_apply, βW_apply, B.Φ_S 𝔐.w_pos.ne', B.Φ_S 𝔐.w_pos.ne', map_smul, map_smul,
    LinearMap.smul_apply, 𝓛_Sh_left]

/-- **Theorem 6.3(b)**: `β_𝒲(u,u') = 0` if `u ∈ E_0^⊥`. -/
theorem βW_eq_zero_left {u : WSpace K} (hu : u ∈ 𝔐.E₀ᗮ) (u' : WSpace K) : 𝔐.βW βK u u' = 0 := by
  obtain ⟨G, hG, -⟩ := 𝔐.exists_of_mem_orthogonal hu
  rw [βW_apply, hG, 𝓛_blaschkeProd_left]

/-- **Theorem 6.3(b)**: `β_𝒲(u,u') = 0` if `u' ∈ E_0^⊥`. -/
theorem βW_eq_zero_right (u : WSpace K) {u' : WSpace K} (hu : u' ∈ 𝔐.E₀ᗮ) :
    𝔐.βW βK u u' = 0 := by
  rw [βW_comm, 𝔐.βW_eq_zero_left βK hu]

/-- `β_𝒲(u,u') = β̂(P_{E_0}u, P_{E_0}u')`. -/
theorem βW_eq_βhat (u u' : WSpace K) : 𝔐.βW βK u u' = 𝔐.βhat βK (𝔐.P u) (𝔐.P u') := by
  have h1 := 𝔐.βW_eq_zero_left βK (𝔐.sub_P_mem_orthogonal u) u'
  have h2 := 𝔐.βW_eq_zero_right βK (𝔐.P u) (𝔐.sub_P_mem_orthogonal u')
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [map_sub, sub_eq_zero] at h2
  rw [h1, h2, βhat_apply]

/-- **Theorem 6.3(b)**: `β̂` is balanced for `S_0`. -/
theorem βhat_isBalanced : IsBalanced (𝔐.βhat βK) 𝔐.S₀ := by
  intro u u'
  have h1 : 𝔐.S₀ u = 𝔐.P (𝔐.S u) := rfl
  have h2 : 𝔐.S₀ u' = 𝔐.P (𝔐.S u') := rfl
  have h3 := 𝔐.βW_isBalanced βK u u'
  rw [βW_eq_βhat, βW_eq_βhat, P_coe, P_coe] at h3
  rw [h1, h2, h3]

/-- **Theorem 6.3(b)**: `‖β̂‖ = ‖β_𝒲‖`. Here: a number `C ≥ 0` is a bound for `β̂` if and only if it is a
bound for `β_𝒲`. -/
theorem formNorm_βhat_le_iff {C : ℝ} (hC : 0 ≤ C) :
    formNorm (𝔐.βhat βK) ≤ C ↔ ∀ u u' : WSpace K, ‖𝔐.βW βK u u'‖ ≤ C * ‖u‖ * ‖u'‖ := by
  rw [formNorm_le_iff _ hC]
  refine ⟨fun h u u' => ?_, fun h u u' => h u u'⟩
  rw [βW_eq_βhat]
  exact (h _ _).trans (by gcongr <;> exact 𝔐.norm_P_apply_le _)

/-! ### Theorem 6.3(c) -/

variable {βK}

/-- **Theorem 6.3(c)**, the first inequality: for `u = a ⊕ x` and `u' = a' ⊕ x'`,
`|β_𝒲(u,u') - β_K(a,a')| ≤ d‖ψ'‖_∞ ϑ ‖Φ_u‖‖Φ_{u'}‖`. -/
theorem norm_βW_sub_le (hβ : IsBalanced βK B.t) (u u' : WSpace K) :
    ‖𝔐.βW βK u u' - βK u.fst u'.fst‖ ≤
      B.d * ‖B.ψ' βK‖ * 𝔐.ϑ * ‖𝔐.Φ u‖ * ‖𝔐.Φ u'‖ := by
  have h (v : WSpace K) (j : Fin B.d) : ∀ i ≤ (j : ℕ), 𝔐.Φ v i = B.Υseq v.fst i := fun i hi => by
    have hi' := hi.trans_lt j.2
    rw [B.Υseq_apply_of_lt _ hi']; exact B.Φ_apply_of_lt 𝔐.w v hi'
  have h1 : 𝔐.βW βK u u' - βK u.fst u'.fst = -∑ j : Fin B.d, B.ψ' βK j *
      ∑ i ∈ Finset.range ((j : ℕ) + 1), theta 𝔐.z (j - i) * pair 𝔐.z i (𝔐.Φ u) (𝔐.Φ u') := by
    rw [βW_apply, 𝓛_apply, B.apply_eq_sum_ψ' hβ, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cauchyCoeff_congr (h u j) (h u' j)]; ring
  rw [h1, norm_neg]
  calc _ ≤ ∑ _j : Fin B.d, ‖B.ψ' βK‖ * (𝔐.ϑ * (‖𝔐.Φ u‖ * ‖𝔐.Φ u'‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        gcongr
        · exact norm_le_pi_norm _ j
        · exact 𝔐.norm_sum_theta_mul_pair_le _ _ j
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Theorem 6.3(c)**, the bound for the norm:
`‖β̂‖ ≤ ‖β_K‖ + d‖ψ'‖_∞ ϑ max{‖Υ‖², ρ^{2d}/w²}`. -/
theorem formNorm_βhat_le (hβ : IsBalanced βK B.t) :
    formNorm (𝔐.βhat βK) ≤ formNorm βK + B.d * ‖B.ψ' βK‖ * 𝔐.ϑ *
      max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / 𝔐.w ^ 2) := by
  have hϑ := 𝔐.ϑ_pos
  have h0 := formNorm_nonneg βK
  set m := max (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2) (B.ρ ^ (2 * B.d) / 𝔐.w ^ 2)
    with hm
  have hm0 : 0 ≤ m := (sq_nonneg _).trans (le_max_left _ _)
  refine (𝔐.formNorm_βhat_le_iff βK (by positivity)).2 fun u u' => ?_
  calc ‖𝔐.βW βK u u'‖ ≤ ‖βK u.fst u'.fst‖ + ‖𝔐.βW βK u u' - βK u.fst u'.fst‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ formNorm βK * ‖u‖ * ‖u'‖ + B.d * ‖B.ψ' βK‖ * 𝔐.ϑ * (m * (‖u‖ * ‖u'‖)) := by
        refine add_le_add ((norm_apply_le_formNorm _ _ _).trans ?_)
          ((𝔐.norm_βW_sub_le hβ u u').trans ?_)
        · gcongr
          · exact norm_fst_le u
          · exact norm_fst_le u'
        · rw [mul_assoc _ ‖𝔐.Φ u‖]
          exact mul_le_mul_of_nonneg_left (B.norm_Φ_mul_norm_Φ_le u u') (by positivity)
    _ = _ := by ring

/-- `β̂(A_0a, A_0b) = β_𝒲(ȷa, ȷb)`. -/
theorem βhat_A₀ (βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ) (a b : K) :
    𝔐.βhat βK (𝔐.A₀ a) (𝔐.A₀ b) = 𝔐.βW βK (inK a) (inK b) :=
  (𝔐.βW_eq_βhat βK _ _).symm

/-- **Theorem 6.3(c)**, the last inequality:
`|β̂(A_0a, A_0b) - β_K(a,b)| ≤ d‖ψ'‖_∞ ‖Υ‖² ϑ ‖a‖‖b‖` for all `a, b ∈ K`. -/
theorem norm_βhat_A₀_sub_le (hβ : IsBalanced βK B.t) (a b : K) :
    ‖𝔐.βhat βK (𝔐.A₀ a) (𝔐.A₀ b) - βK a b‖ ≤
      B.d * ‖B.ψ' βK‖ * ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ * ‖a‖ * ‖b‖ := by
  have hϑ := 𝔐.ϑ_pos
  have hΦ (c : K) : ‖𝔐.Φ (inK c)‖ ≤ ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ * ‖c‖ := by
    rw [B.Φ_inK, B.norm_Υseq]
    exact (B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d)).le_opNorm c
  rw [βhat_A₀]
  refine (𝔐.norm_βW_sub_le hβ (inK a) (inK b)).trans ?_
  calc _ ≤ B.d * ‖B.ψ' βK‖ * 𝔐.ϑ * (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ * ‖a‖) *
        (‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ * ‖b‖) := by
        gcongr <;> exact hΦ _
    _ = _ := by ring

/-! ### Theorem 6.3(d) -/

/-- `‖A_0‖ ≤ 1`. -/
theorem norm_A₀_le_one : ‖𝔐.A₀‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]; exact (𝔐.norm_P_apply_le _).trans_eq (inK.norm_map a)

/-- `A_0^*A_0 = I - ȷ^*P_{E_0^⊥}ȷ`, as an identity between inner products. -/
theorem inner_A₀_A₀ (a b : K) :
    ⟪𝔐.A₀ a, 𝔐.A₀ b⟫_ℂ =
      ⟪a, b⟫_ℂ - ⟪𝔐.E₀ᗮ.starProjection (inK a), 𝔐.E₀ᗮ.starProjection (inK b)⟫_ℂ := by
  set u : WSpace K := inK a with hu
  set v : WSpace K := inK b with hv
  have h1 : ⟪(𝔐.P u : WSpace K), 𝔐.E₀ᗮ.starProjection v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.starProjection_apply_mem _ _) _ (𝔐.P u).2
  have h2 : ⟪𝔐.E₀ᗮ.starProjection u, (𝔐.P v : WSpace K)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).1 (Submodule.starProjection_apply_mem _ _) _ (𝔐.P v).2
  have h3 : ⟪a, b⟫_ℂ = ⟪u, v⟫_ℂ := (inK.inner_map_map a b).symm
  have h4 : ⟪𝔐.A₀ a, 𝔐.A₀ b⟫_ℂ = ⟪(𝔐.P u : WSpace K), (𝔐.P v : WSpace K)⟫_ℂ := rfl
  rw [h3, h4]
  conv_rhs =>
    enter [1]
    rw [← 𝔐.P_add_starProjection u, ← 𝔐.P_add_starProjection v, inner_add_left, inner_add_right,
      inner_add_right, h1, h2]
  ring

/-- `‖A_0^*A_0 - I‖ ≤ Δ²`, from Proposition 6.2(b). -/
theorem norm_adjoint_A₀_comp_A₀_sub_one_le : ‖adjoint 𝔐.A₀ ∘L 𝔐.A₀ - 1‖ ≤ 𝔐.Δ ^ 2 := by
  have hΔ := 𝔐.Δ_nonneg
  refine opNorm_le_bound _ (by positivity) fun b => ?_
  obtain ⟨y, hy⟩ : ∃ y, y = (adjoint 𝔐.A₀ ∘L 𝔐.A₀ - 1) b := ⟨_, rfl⟩
  rw [← hy]
  have h1 : ⟪y, y⟫_ℂ = -⟪𝔐.E₀ᗮ.starProjection (inK y), 𝔐.E₀ᗮ.starProjection (inK b)⟫_ℂ := by
    conv_lhs => enter [3]; rw [hy]
    rw [sub_apply, inner_sub_right, comp_apply, adjoint_inner_right, inner_A₀_A₀,
      clm_one_apply]
    ring
  have h2 : ‖y‖ * ‖y‖ ≤ (𝔐.Δ * ‖y‖) * (𝔐.Δ * ‖b‖) := by
    rw [← norm_inner_self_eq, h1, norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr <;> exact 𝔐.norm_starProjection_orthogonal_inK_le _
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by linarith [h2]) h0

/-- **Theorem 6.3(d)**, the last inequality, for any isometry `J` with `‖J - A_0‖ ≤ Δ²`. -/
theorem norm_βhat_isometry_sub_le (hβ : IsBalanced βK B.t) (J : K →ₗᵢ[ℂ] 𝔐.E₀)
    (hJ : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2) (a b : K) :
    ‖𝔐.βhat βK (J a) (J b) - βK a b‖ ≤
      (B.d * ‖B.ψ' βK‖ * ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ +
        2 * 𝔐.Δ ^ 2 * formNorm (𝔐.βhat βK)) * ‖a‖ * ‖b‖ := by
  have hN := formNorm_nonneg (𝔐.βhat βK)
  have hJA (c : K) : ‖J c - 𝔐.A₀ c‖ ≤ 𝔐.Δ ^ 2 * ‖c‖ :=
    (J.toContinuousLinearMap - 𝔐.A₀).le_of_opNorm_le hJ c
  have hA : ‖𝔐.A₀ a‖ ≤ ‖a‖ := by simpa using 𝔐.A₀.le_of_opNorm_le 𝔐.norm_A₀_le_one a
  have h1 : 𝔐.βhat βK (J a) (J b) - βK a b =
      𝔐.βhat βK (J a - 𝔐.A₀ a) (J b) + 𝔐.βhat βK (𝔐.A₀ a) (J b - 𝔐.A₀ b) +
        (𝔐.βhat βK (𝔐.A₀ a) (𝔐.A₀ b) - βK a b) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]; ring
  rw [h1]
  calc _ ≤ formNorm (𝔐.βhat βK) * (𝔐.Δ ^ 2 * ‖a‖) * ‖b‖ +
        formNorm (𝔐.βhat βK) * ‖a‖ * (𝔐.Δ ^ 2 * ‖b‖) +
          B.d * ‖B.ψ' βK‖ * ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ * ‖a‖ *
            ‖b‖ := by
        refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ (𝔐.norm_βhat_A₀_sub_le hβ a b))
        · refine (norm_apply_le_formNorm _ _ _).trans ?_
          rw [J.norm_map]
          gcongr
          exact hJA a
        · refine (norm_apply_le_formNorm _ _ _).trans ?_
          gcongr
          exact hJA b
    _ = _ := by ring

/-- **Theorem 6.3(d)**: if `Δ ≤ 1/2`, there is an isometry `Ĵ : K → E_0`, namely `A_0(A_0^*A_0)^{-1/2}`, with
`‖Ĵ - A_0‖ ≤ Δ²` and `‖Ĵ - ȷ‖ ≤ 2Δ`, and for every form `β_K` balanced for `t` and all `a, b ∈ K`
`|β̂(Ĵa, Ĵb) - β_K(a,b)| ≤ (d‖ψ'‖_∞ ‖Υ‖² ϑ + 2Δ²‖β̂‖)‖a‖‖b‖`. -/
theorem exists_isometry (hΔ : 𝔐.Δ ≤ 1 / 2) :
    ∃ J : K →ₗᵢ[ℂ] 𝔐.E₀, ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2 ∧
      ‖𝔐.E₀.subtypeL ∘L J.toContinuousLinearMap - inK.toContinuousLinearMap‖ ≤ 2 * 𝔐.Δ ∧
      ∀ βK : K →ₗ[ℂ] K →ₗ[ℂ] ℂ, IsBalanced βK B.t → ∀ a b,
        ‖𝔐.βhat βK (J a) (J b) - βK a b‖ ≤
          (B.d * ‖B.ψ' βK‖ * ‖(B.Υ : K →L[ℂ] EuclideanSpace ℂ (Fin B.d))‖ ^ 2 * 𝔐.ϑ +
            2 * 𝔐.Δ ^ 2 * formNorm (𝔐.βhat βK)) * ‖a‖ * ‖b‖ := by
  have hΔ0 := 𝔐.Δ_nonneg
  have hΔ2 : 𝔐.Δ ^ 2 ≤ 𝔐.Δ := by nlinarith
  obtain ⟨J, hJ⟩ := exists_linearIsometry_near 𝔐.A₀ (by linarith)
    𝔐.norm_adjoint_A₀_comp_A₀_sub_one_le
  have hJA : ‖J.toContinuousLinearMap - 𝔐.A₀‖ ≤ 𝔐.Δ ^ 2 :=
    hJ.trans (mul_le_of_le_one_left (sq_nonneg _) 𝔐.norm_A₀_le_one)
  refine ⟨J, hJA, opNorm_le_bound _ (by positivity) fun a => ?_,
    fun _ hβ => 𝔐.norm_βhat_isometry_sub_le hβ J hJA⟩
  have h1 : (J a : WSpace K) - inK a =
      ((J a - 𝔐.A₀ a : 𝔐.E₀) : WSpace K) - 𝔐.E₀ᗮ.starProjection (inK a) := by
    have h2 : (𝔐.A₀ a : WSpace K) + 𝔐.E₀ᗮ.starProjection (inK a) = inK a :=
      𝔐.P_add_starProjection (inK a)
    rw [Submodule.coe_sub, sub_sub, h2]
  have h3 : ‖((J a - 𝔐.A₀ a : 𝔐.E₀) : WSpace K)‖ ≤ 𝔐.Δ ^ 2 * ‖a‖ :=
    (J.toContinuousLinearMap - 𝔐.A₀).le_of_opNorm_le hJA a
  have h4 := 𝔐.norm_starProjection_orthogonal_inK_le a
  change ‖(J a : WSpace K) - inK a‖ ≤ _
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add h3 h4).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hΔ2 (norm_nonneg a)]

end Model

end InvSubset
