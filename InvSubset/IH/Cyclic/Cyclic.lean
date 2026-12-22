/-
InvSubset/IH/Cyclic/Cyclic.lean — Proposition 3.7 and Theorem 3.5(b), every nonzero vector is
cyclic for the limit operator of a tower.

Paper labels: `prop:cyclic` (Proposition 3.7), `thm:towers` (Theorem 3.5(b)), `lem:paths` (Lemma 3.6),
`eq:tw-transfer` (3.3), `eq:tw-norm` (3.4), `def:tower` (Definition 3.3), `subsec:cyclic` (Section 3.4).

Paper (`sec_towers.tex`):

  "Proposition 3.7. Let T be the limit operator of a tower. For all unit vectors x, y ∈ ℓ² there is a
   polynomial p with Re⟨p(T)x, y⟩ > 0. Consequently every nonzero vector of ℓ² is cyclic for T and for T^*."

  From the proof, which "uses (H3), (H4), (H5), Lemma 3.6 and Theorem 3.5(a)":
   "A coarse level. Choose n_0 ≡ 0 (mod 3) so large that ‖(I−P_{n_0})x‖ ≤ 1/8 and ‖(I−P_{n_0})y‖ ≤ 1/8, and put
    μ = μ_{n_0+1}. […]
    Sequences of signs. […] so that ‖W_ωv − V_{n_0}a‖ ≥ 1/4 for at most a quarter of the sequences ω. The same
    holds for w and a'. Call ω good if ‖W_ωv − V_{n_0}a‖ < 1/4 and ‖W_ωw − V_{n_0}a'‖ < 1/4. At least half of
    the sequences are good. […] By (H5) at the level n_0 […] there is p_ω ∈ 𝒯_{n_0+1} with
    Re⟨p_ω(T_{n_0+1})W_ωv, W_ωw⟩ ≥ μ. For the sequences ω which are not good let p_ω = 0. […] Re⟨Cv,w⟩ ≥ μ/2 […]
    One test for all sequences. […] Re⟨p_N(T_N)v, w⟩ ≥ μ/4.
    Passage to T. […] Re⟨p_N(T)x, y⟩ ≥ μ/4 − 3(‖(I−P_N)x‖ + ‖(I−P_N)y‖) − η̃_N."

Lean:
* `exists_test_good`: the choice of `p_ω`. "At least half of the sequences are good" is not stated. In its place
  the inequality `Re⟨p_ω(T_{n₀+1})v', w'⟩ ≥ μ(1 − 16‖v'−V_{n₀}a‖² − 16‖w'−V_{n₀}a'‖²)`, with `v' = W_ωv` and
  `w' = W_ωw`, which holds for every `ω`, good or not, is averaged; this is Chebyshev's inequality with the same
  numbers (DEVIATIONS IH11.3).
* `exists_test_level`: "one test for all sequences", at the level `N = n₀+1+k`.
* `IsLimitOp.exists_re_inner_pos`: Proposition 3.7, first assertion.
* `towerCyclicity : TowerCyclicity`: Theorem 3.5(b).
* `IsLimitOp.isCyclic`: Proposition 3.7, second assertion, for `T` and for `T^*`. The half for `T^*` comes from
  `isCyclic_adjoint` in `IH/Tower/Hypercyclic.lean` (DEVIATIONS IH2.5(ii)).
-/
import InvSubset.IH.Cyclic.Paths
import InvSubset.IH.Tower.Hypercyclic

open Polynomial Filter Topology Module ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace InvSubset

/-! ### The tests `p_ω` -/

namespace HTower

variable (𝔗 : HTower)

lemma zero_mem_Tests (n : ℕ) : (0 : ℂ[X]) ∈ Tests (𝔗.T n) (𝔗.d n) (𝔗.θ n) :=
  ⟨dvd_zero _, by rw [natDegree_zero]; exact 𝔗.one_le_d n, by simpa [l1] using (𝔗.θ_pos n).le, by simp⟩

lemma norm_Wsgn_le (n : ℕ) (σ : Bool) (x : 𝔗.K (n + 1)) (hx : ‖x‖ ≤ 1 / 4) :
    ‖𝔗.Wsgn n σ x‖ ≤ 3 / 8 := by
  have h := 𝔗.H3_bessel n x
  have h2 : ‖𝔗.Wsgn n σ x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    cases σ
    · show ‖𝔗.Wm n x‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖𝔗.Wp n x‖]
    · show ‖𝔗.Wp n x‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖𝔗.Wm n x‖]
  nlinarith [norm_nonneg x, norm_nonneg (𝔗.Wsgn n σ x)]

/-- (H5) for a good pair, and the zero polynomial otherwise. -/
lemma exists_test_good {n₀ : ℕ} (hn₀ : n₀ % 3 = 0) {a a' : 𝔗.K n₀} (ha : 7 / 8 ≤ ‖a‖)
    (ha1 : ‖a‖ ≤ 1) (ha' : 7 / 8 ≤ ‖a'‖) (ha1' : ‖a'‖ ≤ 1) (v w : 𝔗.K (n₀ + 1)) :
    ∃ p ∈ Tests (𝔗.T (n₀ + 1)) (𝔗.d (n₀ + 1)) (𝔗.θ (n₀ + 1)),
      𝔗.μ (n₀ + 1) * (1 - 16 * ‖v - 𝔗.V n₀ a‖ ^ 2 - 16 * ‖w - 𝔗.V n₀ a'‖ ^ 2) ≤
        (⟪w, aeval (𝔗.T (n₀ + 1)) p v⟫_ℂ).re := by
  have hμ := 𝔗.μ_pos n₀ hn₀
  by_cases hgood : ‖v - 𝔗.V n₀ a‖ < 1 / 4 ∧ ‖w - 𝔗.V n₀ a'‖ < 1 / 4
  · obtain ⟨hv, hw⟩ := hgood
    have hVa : ‖𝔗.V n₀ a‖ = ‖a‖ := (𝔗.V n₀).norm_map a
    have hVa' : ‖𝔗.V n₀ a'‖ = ‖a'‖ := (𝔗.V n₀).norm_map a'
    have hv2 : ‖v‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub (𝔗.V n₀ a) v
      rw [← norm_neg (𝔗.V n₀ a - v), neg_sub] at this
      linarith
    have hw2 : ‖w‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub (𝔗.V n₀ a') w
      rw [← norm_neg (𝔗.V n₀ a' - w), neg_sub] at this
      linarith
    have key : ∀ (σ : Bool) (x : 𝔗.K (n₀ + 1)) (b : 𝔗.K n₀), 7 / 8 ≤ ‖b‖ → ‖x - 𝔗.V n₀ b‖ < 1 / 4 →
        1 / 2 ≤ ‖𝔗.Wsgn n₀ σ x‖ := by
      intro σ x b hb hx
      have h1 := 𝔗.norm_Wsgn_le n₀ σ _ hx.le
      rw [map_sub, 𝔗.Wsgn_V] at h1
      have h2 := norm_le_norm_add_norm_sub (𝔗.Wsgn n₀ σ x) b
      linarith
    obtain ⟨g, hg, hge⟩ := 𝔗.H5 n₀ hn₀ v w hv2 hw2 (key false v a ha hv) (key true w a' ha' hw)
    refine ⟨g, hg, le_trans ?_ hge⟩
    nlinarith [sq_nonneg ‖v - 𝔗.V n₀ a‖, sq_nonneg ‖w - 𝔗.V n₀ a'‖]
  · refine ⟨0, 𝔗.zero_mem_Tests _, ?_⟩
    rw [map_zero, zero_apply, inner_zero_right, Complex.zero_re]
    refine mul_nonpos_of_nonneg_of_nonpos hμ.le ?_
    rw [not_and_or, not_lt, not_lt] at hgood
    rcases hgood with h | h
    · nlinarith [sq_nonneg ‖w - 𝔗.V n₀ a'‖]
    · nlinarith [sq_nonneg ‖v - 𝔗.V n₀ a‖]

/-- "One test for all sequences": at every level `N = n₀+1+k`. -/
theorem exists_test_level {n₀ : ℕ} (hn₀ : n₀ % 3 = 0) {a a' : 𝔗.K n₀} (ha : 7 / 8 ≤ ‖a‖)
    (ha1 : ‖a‖ ≤ 1) (ha' : 7 / 8 ≤ ‖a'‖) (ha1' : ‖a'‖ ≤ 1) (k : ℕ) (v w : 𝔗.K (n₀ + 1 + k))
    (hv1 : ‖v‖ ≤ 1) (hw1 : ‖w‖ ≤ 1)
    (hv : ‖v - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k) (𝔗.V n₀ a)‖ ≤ 1 / 8)
    (hw : ‖w - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k) (𝔗.V n₀ a')‖ ≤ 1 / 8) :
    ∃ g ∈ Tests (𝔗.T (n₀ + 1 + k)) (𝔗.d (n₀ + 1 + k)) (𝔗.θ (n₀ + 1 + k)),
      𝔗.μ (n₀ + 1) / 4 ≤ (⟪w, aeval (𝔗.T (n₀ + 1 + k)) g v⟫_ℂ).re := by
  have hμ := 𝔗.μ_pos n₀ hn₀
  choose p hp hpge using fun ω : Signs k => 𝔗.exists_test_good hn₀ ha ha1 ha' ha1'
    (𝔗.Wpath (n₀ + 1) k ω v) (𝔗.Wpath (n₀ + 1) k ω w)
  obtain ⟨g, hg, hgC⟩ := 𝔗.exists_test_pathOp (n₀ + 1) k p hp
  refine ⟨g, hg, ?_⟩
  -- `Re⟨Cv, w⟩ ≥ μ/2`
  have hC : 𝔗.μ (n₀ + 1) / 2 ≤ (⟪w, 𝔗.pathOp (n₀ + 1) k p v⟫_ℂ).re := by
    rw [inner_pathOp]
    refine le_trans ?_ (avg_mono hpge)
    rw [avg_lin]
    have h1 : ∀ (x : 𝔗.K (n₀ + 1 + k)) (b : 𝔗.K n₀),
        ‖x - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k) (𝔗.V n₀ b)‖ ≤ 1 / 8 →
        avg ℝ k (fun ω => ‖𝔗.Wpath (n₀ + 1) k ω x - 𝔗.V n₀ b‖ ^ 2) ≤ 1 / 64 := by
      intro x b hx
      have h2 := 𝔗.avg_norm_sq_le (n₀ + 1) k (x - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k) (𝔗.V n₀ b))
      simp only [map_sub, Wpath_Vmn] at h2
      refine h2.trans ?_
      nlinarith [norm_nonneg (x - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k) (𝔗.V n₀ b))]
    nlinarith [h1 v a hv, h1 w a' hw]
  -- the error of Lemma 3.6(b)
  have hν : ∑ j ∈ Finset.Ico (n₀ + 1 + 1) (n₀ + 1 + k + 1), 𝔗.ν j ≤ 𝔗.μ (n₀ + 1) / 4 :=
    𝔗.H4_tail n₀ hn₀ _
  have h3 : ‖⟪w, (aeval (𝔗.T (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v⟫_ℂ‖ ≤ 𝔗.μ (n₀ + 1) / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h4 := le_of_opNorm_le _ (hgC.trans hν) v
    have h5 : ‖(aeval (𝔗.T (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v‖ ≤ 𝔗.μ (n₀ + 1) / 4 := by
      nlinarith
    nlinarith [norm_nonneg w, norm_nonneg ((aeval (𝔗.T (n₀ + 1 + k)) g - 𝔗.pathOp (n₀ + 1) k p) v)]
  rw [sub_apply, inner_sub_right] at h3
  have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
  rw [Complex.sub_re] at h6
  linarith

end HTower

/-- **Proposition 3.7**, first assertion. -/
theorem IsLimitOp.exists_re_inner_pos {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}
    (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) {x y : L2} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ p : ℂ[X], 0 < (⟪y, aeval T p x⟫_ℂ).re := by
  -- `P_n x → x`, where `P_n = ι_n ι_n^*`
  have hP : ∀ z : L2, Tendsto
      (fun n => ‖z - ι n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap z)‖) atTop (𝓝 0) := by
    intro z
    have h := ((tendsto_lift_one hι z).const_sub z).norm
    rw [sub_self, norm_zero] at h
    exact h
  -- the coarse level
  obtain ⟨n₀, hn₀, hx0, hy0⟩ : ∃ n₀, n₀ % 3 = 0 ∧
      ‖x - ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap x)‖ ≤ 1 / 8 ∧
      ‖y - ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap y)‖ ≤ 1 / 8 := by
    have h := ((hP x).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num)).and
      ((hP y).eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num))
    obtain ⟨m, hm⟩ := eventually_atTop.1 h
    exact ⟨3 * m, by omega, hm (3 * m) (by omega)⟩
  set a := ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap x with ha
  set a' := ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap y with ha'
  have hbound : ∀ z : L2, ‖z‖ = 1 →
      ‖z - ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z)‖ ≤ 1 / 8 →
      7 / 8 ≤ ‖ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z‖ ∧
        ‖ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z‖ ≤ 1 := by
    intro z hz hz0
    refine ⟨?_, by simpa [hz] using norm_adjoint_iota_apply_le (ι := ι) n₀ z⟩
    have h1 := norm_le_norm_add_norm_sub' z (ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z))
    rw [hz, LinearIsometry.norm_map] at h1
    linarith
  obtain ⟨hax, hax1⟩ := hbound x hx hx0
  obtain ⟨hay, hay1⟩ := hbound y hy hy0
  set μ := 𝔗.μ (n₀ + 1) with hμdef
  have hμ : 0 < μ := 𝔗.μ_pos n₀ hn₀
  -- a fine level
  have hlim : Tendsto (fun n => 3 * (‖x - ι n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap x)‖ +
      ‖y - ι n (ContinuousLinearMap.adjoint (ι n).toContinuousLinearMap y)‖) + 𝔗.etaTail n) atTop (𝓝 0) := by
    simpa using (((hP x).add (hP y)).const_mul 3).add 𝔗.tendsto_etaTail
  obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop (n₀ + 1)).and
    (hlim.eventually_lt_const (show (0 : ℝ) < μ / 4 by positivity))).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN1
  set N := n₀ + 1 + k with hN
  set v := ContinuousLinearMap.adjoint (ι N).toContinuousLinearMap x with hv
  set w := ContinuousLinearMap.adjoint (ι N).toContinuousLinearMap y with hw
  have hdist : ∀ z : L2, ‖z - ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z)‖ ≤ 1 / 8 →
      ‖ContinuousLinearMap.adjoint (ι N).toContinuousLinearMap z - 𝔗.Vmn (Nat.le_add_right (n₀ + 1) k)
        (𝔗.V n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z))‖ ≤ 1 / 8 := by
    intro z hz
    have h1 : ContinuousLinearMap.adjoint (ι N).toContinuousLinearMap
          (ι n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z)) =
        𝔗.Vmn (Nat.le_add_right (n₀ + 1) k)
          (𝔗.V n₀ (ContinuousLinearMap.adjoint (ι n₀).toContinuousLinearMap z)) := by
      rw [← hι.1 n₀]; exact hι.adjoint_iota _ _
    rw [← h1, ← map_sub]
    exact (norm_adjoint_iota_apply_le N _).trans hz
  obtain ⟨p, hp, hpge⟩ := 𝔗.exists_test_level hn₀ hax hax1 hay hay1 k v w
    (by simpa [hx] using norm_adjoint_iota_apply_le (ι := ι) N x)
    (by simpa [hy] using norm_adjoint_iota_apply_le (ι := ι) N y) (hdist x hx0) (hdist y hy0)
  refine ⟨p, ?_⟩
  -- passage to `T`
  have hdeg : p.natDegree ≤ 𝔗.d N := hp.2.1.le
  have hl1 : l1 p ≤ 1 := hp.2.2.1.trans (𝔗.θ_le_one N)
  have hl0 : 0 ≤ l1 p := Grid.l1_nonneg p
  have he0 := 𝔗.etaTail_nonneg N
  have he1 := 𝔗.etaTail_le_one N
  have hnorm : ‖aeval T p‖ ≤ 3 := by
    refine (hT.norm_aeval_le hι hdeg).trans ?_
    have h1 : max ‖aeval (𝔗.T N) p‖ ((1 + 𝔗.τ N) * l1 p) ≤ 2 :=
      max_le (hp.2.2.2.trans (by norm_num)) (by nlinarith [𝔗.τ_le_one N, 𝔗.τ_pos N])
    nlinarith
  have htr : ‖aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)‖ ≤ 𝔗.etaTail N := by
    have h1 := le_of_opNorm_le _ (hT.transfer hι hdeg) v
    have hv1 : ‖v‖ ≤ 1 := by simpa [hx] using norm_adjoint_iota_apply_le (ι := ι) N x
    refine (show ‖aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)‖ ≤ 𝔗.etaTail N * l1 p * ‖v‖ from h1).trans ?_
    have : 𝔗.etaTail N * l1 p ≤ 𝔗.etaTail N := by nlinarith
    nlinarith [norm_nonneg v, mul_nonneg he0 hl0]
  have hsplit : ⟪y, aeval T p x⟫_ℂ = ⟪w, aeval (𝔗.T N) p v⟫_ℂ + (⟪y - ι N w, aeval T p x⟫_ℂ +
      ⟪ι N w, aeval T p (x - ι N v)⟫_ℂ + ⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)⟫_ℂ) := by
    rw [← (ι N).inner_map_map w, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hPw : ‖ι N w‖ ≤ 1 := by
    rw [LinearIsometry.norm_map]; simpa [hy] using norm_adjoint_iota_apply_le (ι := ι) N y
  have herr : ‖⟪y - ι N w, aeval T p x⟫_ℂ + ⟪ι N w, aeval T p (x - ι N v)⟫_ℂ +
      ⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)⟫_ℂ‖ ≤
      3 * (‖x - ι N v‖ + ‖y - ι N w‖) + 𝔗.etaTail N := by
    have h1 : ‖⟪y - ι N w, aeval T p x⟫_ℂ‖ ≤ ‖y - ι N w‖ * 3 := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa [hx] using le_of_opNorm_le _ hnorm x
    have h2 : ‖⟪ι N w, aeval T p (x - ι N v)⟫_ℂ‖ ≤ 3 * ‖x - ι N v‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      have := le_of_opNorm_le _ hnorm (x - ι N v)
      nlinarith [norm_nonneg (aeval T p (x - ι N v)), norm_nonneg (ι N w)]
    have h3 : ‖⟪ι N w, aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)⟫_ℂ‖ ≤ 𝔗.etaTail N := by
      refine (norm_inner_le_norm _ _).trans ?_
      nlinarith [norm_nonneg (aeval T p (ι N v) - ι N (aeval (𝔗.T N) p v)), norm_nonneg (ι N w)]
    refine (norm_add₃_le).trans ?_
    linarith
  have hre := (abs_le.1 ((Complex.abs_re_le_norm _).trans herr)).1
  rw [hsplit, Complex.add_re]
  linarith

/-- **Theorem 3.5(b)**: every nonzero vector is cyclic for the limit operator of a tower. -/
theorem towerCyclicity : TowerCyclicity := by
  intro 𝔗 ι hι T hT x hx
  set M : Submodule ℂ L2 := Submodule.span ℂ (Set.range fun n : ℕ => (⇑T)^[n] x) with hM
  show Dense (M : Set L2)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  by_contra hy0
  have hxn : ‖((‖x‖ : ℂ))⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hyn : ‖((‖y‖ : ℂ))⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  obtain ⟨p, hp⟩ := IsLimitOp.exists_re_inner_pos (show IsLimitOp 𝔗 ι T from hT) hι hxn hyn
  have hmem : aeval T p x ∈ M := by
    rw [aeval_eq_sum_range, sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_apply]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    show (⇑T)^[i] x = (T ^ i) x
    rw [iterate_eq_pow]
  have h0 : ⟪y, aeval T p x⟫_ℂ = 0 := by
    have := (Submodule.mem_orthogonal M y).1 hy _ hmem
    rw [← inner_conj_symm, this, map_zero]
  rw [map_smul, inner_smul_left, inner_smul_right, h0] at hp
  simp at hp

/-- **Proposition 3.7**, second assertion: every nonzero vector is cyclic for `T` and for `T^*`. -/
theorem IsLimitOp.isCyclic {𝔗 : HTower} {ι : ∀ n, 𝔗.K n →ₗᵢ[ℂ] L2} {T : L2 →L[ℂ] L2}
    (hT : IsLimitOp 𝔗 ι T) (hι : IsTowerEmbedding 𝔗 ι) {x : L2} (hx : x ≠ 0) :
    IsCyclic T x ∧ IsCyclic (ContinuousLinearMap.adjoint T) x :=
  ⟨towerCyclicity 𝔗 ι hι T hT x hx, isCyclic_adjoint (towerCyclicity 𝔗 ι hι T hT) hx⟩

end InvSubset
