import InvSubset.IH.Shift.Blaschke

/-!
# The pairing `⟨FG, z^i Θ⟩`

Paper labels: `eq:cv-coeff` (6.3), `eq:cv-pairing` (6.6), `eq:cv-pairingbound` (6.7),
 `thm:cv-modelform` (Theorem 6.3), `sec:conversion` (Section 6).

Paper (`sec_conversion.tex`), Section 6, "Notation for this section":

> For `F, G ∈ ℓ²` let `FG` be the product of the two power series. It need not belong to `ℓ²`, but
> by the Cauchy–Schwarz inequality
> (6.3)  `[FG]_j = Σ_{i≤j} [F]_i [G]_{j-i}`, so `|[FG]_j| ≤ ‖F‖‖G‖`  (`F, G ∈ ℓ²`, `j ≥ 0`).
>
> *A pairing.* For `F, G ∈ ℓ²` and an integer `i ≥ 0` put
> (6.6)  `⟨FG, z^i Θ⟩ = Σ_{m≥i} [FG]_m \overline{[Θ]_{m-i}}`.
> [...] For all `F, G ∈ ℓ²` and `i ≥ 0`,
> (6.7) `|⟨FG, z^i Θ⟩| ≤ ‖F‖‖G‖` and `⟨(ΘF)G, z^i Θ⟩ = [FG]_i`. To see this, let `W` be the
> bilateral shift on `ℓ²(ℤ)`, `(Wx)_m = x_{m-1}`. [...] Given `F, G ∈ ℓ²`, define `x, y ∈ ℓ²(ℤ)` by
> `x_m = [F]_m` for `m ≥ 0` and `x_m = 0` for `m < 0`, and by `y_m = \overline{[G]_{-m}}` for
> `m ≤ 0` and `y_m = 0` for `m > 0`. Then [...]
> `⟨x, W^i Θ(W)y⟩ = Σ_{n≥0} \overline{[Θ]_n} ⟨x, W^{n+i}y⟩ = ⟨FG, z^i Θ⟩`, which gives the
> inequality.

They are used in the proof of

> **Theorem 6.3(b).** For `F, G ∈ ℓ²` let
> `ℒ(F, G) = Σ_{j<d} ψ'_j ([FG]_j - Σ_{i≤j} [Θ]_{j-i} ⟨FG, z^i Θ⟩)`, with the numbers `⟨FG, z^i Θ⟩`
> of (6.6). Then `ℒ` is a bounded symmetric bilinear form on `ℓ²`, and `ℒ(zF, G) = ℒ(F, zG)` and
> `ℒ(ΘF, G) = 0` for all `F, G ∈ ℓ²`. [...]

**Lean.** `cauchyCoeff F G j` is `[FG]_j`, and `pair z i F G` is `⟨FG, z^i Θ⟩`, a bilinear form on
`ℓ²(ℕ)`. In `ℓ²(ℤ)`, `biSh` is `W`, `inclPos F` is `x`, and `inclNeg (star G)` is `y`.
* (6.3): the definition of `cauchyCoeff`, and `norm_cauchyCoeff_le`.
* (6.7): `norm_pair_le` (P2) and `pair_blaschkeProd_left` (P3).
* `ℒ(zF, G) = ℒ(F, zG)`: `cauchyCoeff_Sh_left` and `pair_Sh_left` (P1).
* `[(ΘF)G]_j = Σ_{i≤j} [Θ]_{j-i} [FG]_i`: `cauchyCoeff_blaschkeProd` (P4).
* Symmetry: `cauchyCoeff_comm` and `pair_comm`.

The proof of (6.7) is the paper's.

**Where Lean differs from the paper** (`DEVIATIONS.md`, Sh4). The paper defines the pairing by the
series (6.6) and then shows that it is `⟨x, W^i Θ(W)y⟩`; `pair` is defined as this inner product,
and the series is not formalized. So (P1) and the symmetry, which one reads off from (6.6), are
proved here, from `W^* Θ(W) = Θ(W) W^*` and on basis vectors. `pair_single_single`,
`⟨z^j z^k, z^i Θ⟩ = \overline{[Θ]_{j+k-i}}` (and `0` if `j + k < i`), agrees with (6.6). Manuscript
to follow: no.
-/

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace InvSubset

local notation "ℓ²(" ι ")" => lp (fun _ : ι => ℂ) 2

attribute [-simp] lp.coeFn_add lp.coeFn_sub lp.coeFn_neg lp.coeFn_smul

/-! ### Coefficients of a product -/

/-- The paper's `[FG]_j = Σ_{i ≤ j} F_i G_{j-i}`. -/
def cauchyCoeff (F G : ℕ → ℂ) (j : ℕ) : ℂ := ∑ i ∈ Finset.range (j + 1), F i * G (j - i)

theorem cauchyCoeff_eq_coeff (F G : ℕ → ℂ) (j : ℕ) :
    cauchyCoeff F G j = PowerSeries.coeff j (PowerSeries.mk F * PowerSeries.mk G) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [cauchyCoeff]

theorem cauchyCoeff_comm (F G : ℕ → ℂ) (j : ℕ) : cauchyCoeff F G j = cauchyCoeff G F j := by
  rw [cauchyCoeff_eq_coeff, cauchyCoeff_eq_coeff, mul_comm]

/-- `[(zF)G]_j = [F(zG)]_j`. -/
theorem cauchyCoeff_Sh_left (F G : ℓ²(ℕ)) (j : ℕ) :
    cauchyCoeff (Sh F) G j = cauchyCoeff F (Sh G) j := by
  have h (A : ℓ²(ℕ)) : PowerSeries.mk (Sh A : ℕ → ℂ) = PowerSeries.X * PowerSeries.mk A := by
    ext n; cases n <;> simp [PowerSeries.coeff_succ_X_mul]
  rw [cauchyCoeff_eq_coeff, cauchyCoeff_eq_coeff, h, h]
  congr 1; ring

/-! ### The bilateral shift -/

/-- The bilateral shift `W` on `ℓ²(ℤ)`. -/
def biSh : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ) :=
  (lpExtend (fun n : ℤ => n + 1) (add_left_injective 1)).toContinuousLinearMap

@[simp] theorem biSh_apply (x : ℓ²(ℤ)) (n : ℤ) : biSh x n = x (n - 1) := by
  have := lpExtend_apply (fun n : ℤ => n + 1) (add_left_injective 1) x (n - 1)
  simp only [sub_add_cancel] at this
  exact this

@[simp] theorem norm_biSh_apply (x : ℓ²(ℤ)) : ‖biSh x‖ = ‖x‖ := LinearIsometry.norm_map _ x

theorem norm_biSh_le_one : ‖biSh‖ ≤ 1 := opNorm_le_one_of_norm_map norm_biSh_apply

@[simp] theorem adjoint_biSh_apply (x : ℓ²(ℤ)) (n : ℤ) : adjoint biSh x n = x (n + 1) :=
  adjoint_lpExtend_apply _ (add_left_injective 1) x n

theorem commute_adjoint_biSh : Commute (adjoint biSh) biSh := by
  ext x n; simp

theorem biSh_pow_apply (i : ℕ) (x : ℓ²(ℤ)) (n : ℤ) : (biSh ^ i) x n = x (n - i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, biSh_apply, ih, Nat.cast_succ, sub_sub, add_comm (1 : ℤ)]

theorem norm_biSh_pow_apply (i : ℕ) (x : ℓ²(ℤ)) : ‖(biSh ^ i) x‖ = ‖x‖ := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, norm_biSh_apply, ih]

/-- The inclusion `ι : ℓ²(ℕ) → ℓ²(ℤ)`. -/
def inclPos : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℤ) := lpExtend (fun n : ℕ => (n : ℤ)) Nat.cast_injective

/-- The reflected inclusion `ℓ²(ℕ) → ℓ²(ℤ)`: coordinate `n` goes to place `-n`. -/
def inclNeg : ℓ²(ℕ) →ₗᵢ[ℂ] ℓ²(ℤ) :=
  lpExtend (fun n : ℕ => -(n : ℤ)) (neg_injective.comp Nat.cast_injective)

@[simp] theorem inclPos_apply_natCast (F : ℓ²(ℕ)) (n : ℕ) : inclPos F n = F n :=
  lpExtend_apply (fun n : ℕ => (n : ℤ)) Nat.cast_injective F n

theorem inclPos_apply_of_neg (F : ℓ²(ℕ)) {n : ℤ} (hn : n < 0) : inclPos F n = 0 :=
  lpExtend_apply_of_not _ _ _ fun i => by omega

theorem inclNeg_apply_neg (F : ℓ²(ℕ)) (n : ℕ) : inclNeg F (-(n : ℤ)) = F n :=
  lpExtend_apply (fun n : ℕ => -(n : ℤ)) _ F n

theorem inclNeg_apply_of_pos (F : ℓ²(ℕ)) {n : ℤ} (hn : 0 < n) : inclNeg F n = 0 :=
  lpExtend_apply_of_not _ _ _ fun i => by omega

/-- `ι U = W ι`. -/
theorem inclPos_Sh (F : ℓ²(ℕ)) : inclPos (Sh F) = biSh (inclPos F) := by
  ext n
  rw [biSh_apply]
  rcases lt_or_ge n 0 with hn | hn
  · rw [inclPos_apply_of_neg _ hn, inclPos_apply_of_neg _ (by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases m with
    | zero => rw [inclPos_apply_natCast, inclPos_apply_of_neg _ (by simp)]; simp
    | succ m =>
      rw [inclPos_apply_natCast, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) by push_cast; ring,
        inclPos_apply_natCast, Sh_apply_succ]

/-- The reflected inclusion turns `U` into `W^*`. -/
theorem inclNeg_Sh (F : ℓ²(ℕ)) : inclNeg (Sh F) = adjoint biSh (inclNeg F) := by
  ext n
  rw [adjoint_biSh_apply]
  rcases lt_or_ge 0 n with hn | hn
  · rw [inclNeg_apply_of_pos _ hn, inclNeg_apply_of_pos _ (by omega)]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hn)
    obtain rfl : n = -(m : ℤ) := by omega
    cases m with
    | zero => rw [inclNeg_apply_neg, inclNeg_apply_of_pos _ (by simp)]; simp
    | succ m =>
      rw [inclNeg_apply_neg, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
        inclNeg_apply_neg, Sh_apply_succ]

theorem star_Sh (F : ℓ²(ℕ)) : star (Sh F) = Sh (star F) := by
  ext n; cases n <;> simp [lp.star_apply]

/-! ### The pairing -/

variable {L : ℕ} {z : Fin L → ℂ}

/-- The vector `W^i Θ(W) y` of `ℓ²(ℤ)`, where `y = inclNeg (star G)`, that is,
`y_m = \overline{G_{-m}}` for `m ≤ 0` and `y_m = 0` for `m > 0`. -/
def pairVec (z : Fin L → ℂ) (i : ℕ) (G : ℓ²(ℕ)) : ℓ²(ℤ) :=
  (biSh ^ i) (blaschkeProd z biSh (inclNeg (star G)))

/-- `pair_i(F, G)`, the paper's `⟨FG, z^i Θ⟩`: the inner product `⟨x, W^i Θ(W)y⟩` in
`ℓ²(ℤ)`, a bilinear form on `ℓ²(ℕ)`. -/
def pair (z : Fin L → ℂ) (i : ℕ) : ℓ²(ℕ) →ₗ[ℂ] ℓ²(ℕ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun F G => ⟪pairVec z i G, inclPos F⟫_ℂ)
    (fun F F' G => by simp)
    (fun c F G => by simp)
    (fun F G G' => by simp [pairVec])
    (fun c F G => by simp [pairVec, mul_comm])

theorem pair_apply (z : Fin L → ℂ) (i : ℕ) (F G : ℓ²(ℕ)) :
    pair z i F G = ⟪(biSh ^ i) (blaschkeProd z biSh (inclNeg (star G))), inclPos F⟫_ℂ := rfl

/-- (P1): `pair_i(U F, G) = pair_i(F, U G)`. -/
theorem pair_Sh_left (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) (F G : ℓ²(ℕ)) :
    pair z i (Sh F) G = pair z i F (Sh G) := by
  have h : Commute (adjoint biSh) (biSh ^ i * blaschkeProd z biSh) :=
    (commute_adjoint_biSh.pow_right i).mul_right
      (blaschkeProd_commute hz norm_biSh_le_one commute_adjoint_biSh)
  rw [pair_apply, pair_apply, inclPos_Sh, ← adjoint_inner_left, star_Sh, inclNeg_Sh]
  congr 1
  exact congrArg (fun T : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ) => T (inclNeg (star G))) h.eq

/-- **(6.7)**, the inequality (P2): `|pair_i(F, G)| ≤ ‖F‖ ‖G‖`. -/
theorem norm_pair_le (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) (F G : ℓ²(ℕ)) :
    ‖pair z i F G‖ ≤ ‖F‖ * ‖G‖ := by
  rw [pair_apply, mul_comm]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_biSh_pow_apply, norm_blaschkeProd_apply hz norm_biSh_apply, LinearIsometry.norm_map,
    LinearIsometry.norm_map, norm_star]

/-- `⟨x, W^i y⟩ = [FG]_i`, in the notation of the paper's proof of (6.7). -/
theorem inner_biSh_pow_inclNeg (i : ℕ) (F G : ℓ²(ℕ)) :
    ⟪(biSh ^ i) (inclNeg (star G)), inclPos F⟫_ℂ = cauchyCoeff F G i := by
  rw [lp.inner_eq_tsum, cauchyCoeff, ← Nat.cast_injective.tsum_eq (f := fun n : ℤ => _),
    tsum_eq_sum (s := Finset.range (i + 1))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [biSh_pow_apply, inclPos_apply_natCast, show (n : ℤ) - i = -((i - n : ℕ) : ℤ) by omega,
      inclNeg_apply_neg]
    simp [lp.star_apply]
  · intro n hn
    rw [biSh_pow_apply, inclNeg_apply_of_pos _ (by simp at hn; omega), inner_zero_left]
  · intro n hn
    by_contra h
    apply hn
    dsimp only
    rw [inclPos_apply_of_neg _ (by by_contra h'; exact h ⟨n.toNat, by omega⟩), inner_zero_right]

/-- **(6.3)**, the inequality: `|[FG]_j| ≤ ‖F‖ ‖G‖`. -/
theorem norm_cauchyCoeff_le (F G : ℓ²(ℕ)) (j : ℕ) : ‖cauchyCoeff F G j‖ ≤ ‖F‖ * ‖G‖ := by
  rw [← inner_biSh_pow_inclNeg, mul_comm]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [norm_biSh_pow_apply, LinearIsometry.norm_map, LinearIsometry.norm_map, norm_star]

/-- **(6.7)**, the equality (P3): `pair_i(Θ(U)F, G) = [FG]_i`. -/
theorem pair_blaschkeProd_left (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) (F G : ℓ²(ℕ)) :
    pair z i (blaschkeProd z Sh F) G = cauchyCoeff F G i := by
  have h1 : inclPos (blaschkeProd z Sh F) = blaschkeProd z biSh (inclPos F) :=
    congrArg (fun T : ℓ²(ℕ) →L[ℂ] ℓ²(ℤ) => T F)
      (comp_blaschkeProd hz norm_Sh_le_one norm_biSh_le_one
        (D := inclPos.toContinuousLinearMap) (by ext1 F; exact inclPos_Sh F))
  have h2 : (biSh ^ i) (blaschkeProd z biSh (inclNeg (star G))) =
      blaschkeProd z biSh ((biSh ^ i) (inclNeg (star G))) :=
    congrArg (fun T : ℓ²(ℤ) →L[ℂ] ℓ²(ℤ) => T (inclNeg (star G)))
      (blaschkeProd_commute hz norm_biSh_le_one ((Commute.refl biSh).pow_left i)).eq
  rw [pair_apply, h1, h2, inner_blaschkeProd_apply hz norm_biSh_apply, inner_biSh_pow_inclNeg]

/-- (P4): `[(Θ(U)F) G]_j = Σ_{i ≤ j} θ_{j-i} [FG]_i`. -/
theorem cauchyCoeff_blaschkeProd (hz : ∀ k, ‖z k‖ < 1) (F G : ℓ²(ℕ)) (j : ℕ) :
    cauchyCoeff (blaschkeProd z Sh F) G j =
      ∑ i ∈ Finset.range (j + 1), theta z (j - i) * cauchyCoeff F G i := by
  have h (A B : ℕ → ℂ) : PowerSeries.mk (cauchyCoeff A B) =
      PowerSeries.mk A * PowerSeries.mk B := by
    ext n; rw [PowerSeries.coeff_mk, cauchyCoeff_eq_coeff]
  have h1 : (blaschkeProd z Sh F : ℕ → ℂ) = cauchyCoeff F (theta z) := by
    funext k
    rw [blaschkeProd_Sh_apply hz, cauchyCoeff]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ∑ i ∈ Finset.range (j + 1), theta z (j - i) * cauchyCoeff F G i =
      cauchyCoeff (cauchyCoeff F G) (theta z) j :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, h2, cauchyCoeff_eq_coeff, cauchyCoeff_eq_coeff, h, h]
  congr 1; ring

/-! ### Symmetry -/

theorem Sh_single (n : ℕ) (c : ℂ) : Sh (lp.single 2 n c) = lp.single 2 (n + 1) c :=
  lpExtend_single _ Nat.succ_injective n c

theorem pair_single_left (hz : ∀ k, ‖z k‖ < 1) (i j : ℕ) (G : ℓ²(ℕ)) :
    pair z i (lp.single 2 j 1) G = pair z i e0 ((Sh ^ j) G) := by
  induction j generalizing G with
  | zero => rfl
  | succ j ih => rw [← Sh_single, pair_Sh_left hz, ih, ← mul_apply_eq_comp, ← pow_succ]

theorem Sh_pow_e0 (n : ℕ) : (Sh ^ n) e0 = lp.single 2 n 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, Sh_single]

/-- `pair` as a bounded bilinear map. -/
def pairL (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) →L[ℂ] ℂ :=
  (pair z i).mkContinuous₂ 1 fun F G => by simpa using norm_pair_le hz i F G

theorem pairL_apply (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) (F G : ℓ²(ℕ)) :
    pairL hz i F G = pair z i F G := rfl

/-- `pair_i(F, G) = pair_i(G, F)`. -/
theorem pair_comm (hz : ∀ k, ‖z k‖ < 1) (i : ℕ) (F G : ℓ²(ℕ)) : pair z i F G = pair z i G F := by
  suffices h : pairL hz i = (pairL hz i).flip from
    congrArg (fun T : ℓ²(ℕ) →L[ℂ] ℓ²(ℕ) →L[ℂ] ℂ => T F G) h
  refine lp.ext_continuousLinearMap (by simp) fun j => ?_
  ext1
  refine lp.ext_continuousLinearMap (by simp) fun k => ?_
  ext1
  change pair z i (lp.single 2 j 1) (lp.single 2 k 1) = pair z i (lp.single 2 k 1) (lp.single 2 j 1)
  rw [pair_single_left hz, pair_single_left hz, ← Sh_pow_e0, ← Sh_pow_e0, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]

/-- The matrix of `pair_i`: `pair_i(e_j, e_k) = \overline{θ_{j+k-i}}`, and `0` if `j + k < i`. So
`pair_i(F, G) = Σ_{j,k} F_j G_k \overline{θ_{j+k-i}}` for finitely supported `F`, `G`, which is
(6.6). -/
theorem pair_single_single (hz : ∀ k, ‖z k‖ < 1) (i j k : ℕ) :
    pair z i (lp.single 2 j 1) (lp.single 2 k 1) =
      if i ≤ j + k then conj (theta z (j + k - i)) else 0 := by
  have hstar : star e0 = e0 := by ext n; cases n <;> simp [lp.star_apply]
  have hneg : inclNeg e0 = inclPos e0 := by
    rw [e0, inclNeg, inclPos, lpExtend_single, lpExtend_single]; simp
  have hθ : blaschkeProd z biSh (inclPos e0) = inclPos (theta z) :=
    (congrArg (fun T : ℓ²(ℕ) →L[ℂ] ℓ²(ℤ) => T e0)
      (comp_blaschkeProd hz norm_Sh_le_one norm_biSh_le_one
        (D := inclPos.toContinuousLinearMap) (by ext1 F; exact inclPos_Sh F))).symm
  have hs : inclPos (lp.single 2 (j + k) 1) = lp.single 2 ((j + k : ℕ) : ℤ) 1 :=
    lpExtend_single _ _ _ _
  rw [pair_comm hz, pair_single_left hz, ← Sh_pow_e0, ← mul_apply_eq_comp, ← pow_add, Sh_pow_e0,
    pair_comm hz, pair_apply, hstar, hneg, hθ, add_comm k j, hs, lp.inner_single_right,
    biSh_pow_apply]
  split_ifs with h
  · rw [show ((j + k : ℕ) : ℤ) - i = ((j + k - i : ℕ) : ℤ) by omega, inclPos_apply_natCast]; simp
  · rw [inclPos_apply_of_neg _ (by omega)]; simp

end InvSubset
