# DEVIATIONS: where the Lean development does not follow the paper word for word

"The paper" is *An invertible Hilbert space counterexample to the invariant subset problem which is not weakly
mixing*, in its numbering and letters. This file lists every place where the *form of a statement* or the *proof
route* in Lean differs from the paper, so that the gap between what Lean checks and what the text says can be weighed
item by item.

The paper is cited by LaTeX label and number, for example `lem:balanced` (Lemma 2.2). A number that stands
alone has its label at another place in this file.

The names of the items are stable, because Lean files refer to them; they are not consecutive, and gaps carry no
meaning. The headings IH-1 to IH-13 are the parts in which the development was written, and IH9.3 is the third item of
IH-9. The names `F…` are used in two sections, so they are always quoted with the section name ("Forms F4", "Gadget
F4").

## Statements (`Statement.lean`)

- **S2. Weak mixing** is defined as in `sec:intro` (Section 1): `T ⊕ T` is topologically transitive on `X × X`. The
  paper recalls there that on a separable Banach space this holds if and only if `T ⊕ T` is hypercyclic, by Birkhoff's
  theorem; for `X ≠ 0` this is proved in `InvSubset/Sanity.lean` (`isWeaklyMixing_iff_exists_isHypercyclic`; for `ℓ²`,
  `isWeaklyMixing_L2_iff`). So `MainTheorem` says of `R` and `R⁻¹` what Theorem 1.1 says, in either form. "`T ⊕ T` has
  no cyclic vector" uses `T.prodMap T` on `X × X`, whose topology is that of `X ⊕ X`.
- **S3. The Hypercyclicity Criterion** is the Bès–Peris form (an increasing `n_k`, dense `X₀` and `Y₀`, arbitrary maps
  `S_k`). The paper names the criterion and does not restate it. "Does not satisfy the Hypercyclicity Criterion" is
  derived from HC ⇒ weak mixing (`weaklyMixing_of_HC`, elementary); the paper cites [Bès–Peris 1999, Theorem 2.3] at
  this point.
- **S9. `MainTheorem`, `thm:main` (Theorem 1.1).** (i) "`R` is invertible" is stated by taking `R : ℓ² ≃L[ℂ] ℓ²` with
  underlying operator `(1−α)•1 + α•T`; `R⁻¹` is `R.symm`. (ii) `β` is `L2 →ₗ[ℂ] L2 →ₗ[ℂ] ℂ` with `∃ C, ‖β x y‖ ≤
  C‖x‖‖y‖`; this is "bounded", with no explicit constant, as in the paper. (iii) All the properties listed after
  "Consequently" are part of the statement. The remarks after the theorem (for example `‖R − I‖ ≤ 4α`) are not. (iv)
  `MainTheorem` has the bound `‖T‖ < (1−α)/α` beside `‖T‖ ≤ 3`. The theorem lists `‖T‖ ≤ 3` only; the other bound is a
  step in its proof (`subsec:proofmain`, Section 7.2). So the Lean statement implies the printed one.

## Statement of Appendix A (`StatementAppendix.lean`)

`app:bcnr` (Appendix A), with the definitions of blocks, tests and towers that its statement needs (S8, S10). `MainTheorem`
does not mention anything of this file; the proof of Theorem 1.1 uses S8, S10 and nothing of SA1–SA4.
`InvSubset/Sanity.lean` checks the definition of a tower, and `InvSubset/IH/Appendix/Sanity.lean` checks the definitions of
SA1 and SA2 against the grid of `InvSubset/Gadget/`.

- **S8. `ℓ²` indexing.** `unitVec j = lp.single 2 j 1` for `j ≥ 0`; the paper's `b_{j+1}`.
- **S10. `HTower`, `def:tower` (Definition 3.3).** (i) It has (H1)–(H5) and not (H6), hence no `q_n`, `c_n`. **This
  does not enlarge the class of towers:** `HTower.exists_H6` (`InvSubset/Sanity.lean`) proves that every `HTower`
  satisfies (H6) with `q_n = f`, `c_n = 1`. Reason: (H6) is then (H1) for the polynomial `f`, with `|f|₁ = 1`; and
  (H5) at level `0` forces `d_1 ≥ 3`, so `deg f = 1 < d_n` at the levels `n ≡ 2`. (ii) The base `(K₀, T₀, e₀) = (ℂ, 0,
  1)` is encoded up to an isometry as `d₀ = 1`, `T₀ = 0`, `‖e₀‖ = 1`. (iii) The normalization `‖e_n‖ = 1` of the
  paper's blocks is the field `e_norm`, since `IsBlock` does not contain it. (iv) The maximum in (H1) is split into
  two fields. (v) The tail condition of (H4) is stated for partial sums; `HTower.H4_tsum` gives the infinite sum. (vi)
  `Re⟨g(T_{n+1})v, w⟩` is `(⟪w, g(T_{n+1}) v⟫_ℂ).re`, because Mathlib's inner product is linear in the second
  variable. (vii) The spaces `K_n` live in `Type`. (viii) The values `η_0`, `ν_0`, `μ_0`, and `μ_{n+1}` for `n ≢ 0
  (mod 3)`, are dummies on which nothing is required. The paper says after Theorem 3.5 that its parts (a) and (b) use
  only (H1)–(H5); the Lean statement rests on this.
- **SA1. `GroupGrid`, `def:multigroup` (Definition 4.3).** The paper builds the space `E`, the chain vectors `h_{r,i}`
  by `eq:gadget` (4.13), and then `S` by `S h_k = h_{k+1}`. `GroupGrid` is a property of a given block `(E, S, x)`:
  there are an orthonormal basis `φ_{r,i}` and isometries `J_g` such that the vectors `h_k = S^k x` satisfy (4.13).
  The two say the same, because the chain vectors form a basis. That the grid of `Gadget.MGData` has the property is
  `Gadget.MGData.groupGrid`.
- **SA2. `SepLevel`, hypothesis (B1).** The conditions `eq:mg-u` (4.14) are replaced by two weaker ones: `κ` stands
  for `C_1 ≥ κ`, `1` stands for `M_0 ≥ 1`, and the condition on `C_2` is left out. `B` is any upper bound, not the
  least one. So the towers of `IsBCNRTower` include those of the paper (`Gadget.MGData.small_of_multigroup`,
  `long_of_multigroup`). The functionals `ξ_i` are data with the property that determines them (`SepLevel.κ_eq`). The
  proofs of the appendix use only these two consequences of (4.14).
- **SA3. The towers of BCNR.** That the towers of [BCNR, Section 5.b] satisfy (H1)–(H5), (B1) and (B2) is a
  statement about the preprint and is not formalized. It was checked by reading the source of the preprint
  (arXiv:2612.17942v1): the grid and the scales of [BCNR, Proposition 3.1, Step 1], the conditions of its Step 2,
  `V_n` and `e_{n+1} = J_−e_n` at the separation steps, and `V_n = J`, `e_{n+1} = Je_n`, `h_{0,i} = Jt^ie` at the
  conversion steps.
- **SA4. `AppendixA`, `cor:bw-HC` (Corollary A.2).** The last sentence of the corollary is left out, for the reason in
  SA3. "Equivalently, `T ⊕ T` is hypercyclic" is stated as a second conclusion, so the equivalence of [Bès–Peris 1999,
  Theorem 2.3] is not needed as an input. The limit operator is given as in S11.

## Proof routes

- **S11. `TowerCyclicity`, `thm:towers` (Theorem 3.5(b)).** The limit operator is "any `T ∈ B(ℓ²)` with `ι_n T_n ι_n^*
  → T` strongly" for any isometries `ι_n` with `eq:tw-iota` (3.2) (`IsTowerEmbedding`). In the paper the convergence
  is strong-* and the `ι_n` are built recursively; every choice of `ι_n` with (3.2) arises in that way, and the strong
  limit is unique. Existence of `T` (Theorem 3.5(a)) and cyclicity for `T*` (last sentence of `prop:cyclic`
  (Proposition 3.7)) are not part of the statement; they are proved separately (IH2.3, IH11.6). `TowerCyclicity` is
  defined in `InvSubset/IH/Tower/Limit.lean` and proved in `InvSubset/IH/Cyclic/Cyclic.lean` (`towerCyclicity`). It is
  a step of the proof of Theorem 1.1 and not a trusted statement.
- **R1. `lem:balanced` (Lemma 2.2(b))** (`not_weaklyMixing_of_balanced`) follows the paper and is stated for any
  topological vector space with continuous addition (the paper says Hausdorff; Hausdorffness is not used).
- **R2. `lem:balanced` (Lemma 2.2(a))** (`not_isCyclic_prodMap_of_balanced`) is stated for any topological `ℂ`-vector
  space (no Hausdorffness, no continuity of the operations), with `β` jointly continuous. Route: the paper's. The
  functional `(a,c) ↦ β(a,y) − β(x,c)` gives `β(x,·) = 0`; then for each `b` the functional `(a,c) ↦ β(a,b)` vanishes
  on the orbit (`β(Tⁿx,b) = β(x,Tⁿb) = 0`), hence everywhere.
- **R3. `lem:balanced` (Lemma 2.2(c))** (`IsBalanced.symm`) is stated for `R : X ≃L[ℂ] X` ("invertible" = a continuous
  linear equivalence). The equivalence of `sec:intro` (Section 1), [Ansari, Khani-Robati, Hedayatian 2018, Prop. 6],
  is not quoted but proved, in both directions (`isStronglyHypercyclic_iff`).
- **R7. `lem:hankel` (Lemma 2.3)** (`Blocks/Hankel`). (i) The symbol is any `ψ : ℕ → ℂ`, truncated by `truncSymbol d
  ψ` (`ψ_m := 0` for `m ≥ d`); this is the paper's "`(ψ_0, …, ψ_{d-1})` extended by `ψ_m = 0`". (ii) Part (a) is
  proved for all `i, j ∈ ℕ` (both sides vanish once `i ≥ d` or `j ≥ d`), and part (c) is proved for *every* form
  balanced for `t`, with its own symbol `ψ_m = β(e, tᵐe)`, and then specialized to the Hankel form of (b); both are
  strengthenings. (iii) The Hankel form is built with `Matrix.toLinearMap₂` on the basis `(tⁱe)`. (iv) Added:
  `IsBalanced.eq_hankelForm` (every balanced form on a block is the Hankel form with its own symbol; (a)+(b)
  combined). The remark before the lemma, `‖A tⁱe‖ ≤ C ∀ i ⇒ ‖A‖ ≤ κC`, is `IsBlock.opNorm_le_kappa_mul`, with `κ`,
  `κ'` defined through `Basis.coord`. The `κ` results assume `FiniteDimensional ℂ K` as an instance (it follows from
  `IsBlock`; see `IsBlock.finiteDimensional`). (v) `‖e‖ = 1` is not assumed.
- **R8. `lem:matrix` (Lemma 2.4)** (`Blocks/MatrixNorm`). (i) `‖β‖` is `formNorm β`, the operator norm of `β` as an
  element of `E →L[ℂ] E →L[ℂ] ℂ` (finite-dimensional `E`); `formNorm_le_iff` shows it is the paper's `sup{|β(x,y)| :
  ‖x‖, ‖y‖ ≤ 1}`. (ii) "The operator norm of `B` on `ℓ²(I)`" is `‖Matrix.toEuclideanCLM B‖`. (iii) (b) is proved
  through the general Schur test `‖B‖ ≤ √(RC)` (row sums `≤ R`, column sums `≤ C`); the count version adds the
  hypothesis `0 ≤ M` (implied by `|B_kl| ≤ M` when `I ≠ ∅`). (iv) (c) is proved for an arbitrary finite family `(h_a)`
  and arbitrary coefficients (no basis property needed), then stated for a `Basis` with `w_{ka} = h.repr φ_k a`.
- **R9. `lem:limitform` (Lemma 2.5), exact case only** (`Forms/Limit`). (o) The file proves the case `ε_n = 0` of
  Lemma 2.5; the lemma with summable errors is in `IH/Forms/LimitApprox` (items IH1.1 and IH1.3). (i) Route: the
  paper's, `β(x,y) := lim_n β_n(ι_n^*x, ι_n^*y)` on all of `H`. In the exact case the sequence is eventually constant
  on `𝒟` (`apply_lift_eq`). Balance is proved on `𝒟` and extended by continuity, whereas the paper proves it on all of
  `H` at once. (ii) `M := sup_n ‖β_n‖` is replaced by a hypothesis `0 ≤ M` with `‖β_n(x,y)‖ ≤ M‖x‖‖y‖` for all `n`
  (variant: `formNorm β_n ≤ M`); the conclusion `‖β‖ ≤ M` is `‖β(x,y)‖ ≤ M‖x‖‖y‖`. (iii) "Bounded" in the uniqueness
  clause is `∃ C, ‖β'(x,y)‖ ≤ C‖x‖‖y‖`. (iv) Strong convergence `ι_n T_n ι_n^* → T` is stated exactly as in
  `TowerCyclicity`; `H` is a complete inner product space.

## Forms (`InvSubset/Forms/`)

- **F1. Row forms and functionals**, `subsec:rowforms` (Section 5.1). `rowForm χ` is `hankelForm` on the block `(E, S,
  h_{0,0})` (`Grid.isBlock_S`). A functional `Λ` on `ℂ[X,z]` is represented by its values on monomials, `lam R b =
  Λ(X^R z^b)` (a linear functional is determined by them); `LamVanishes` is "`Λ(X^R F) = 0` for `R ≥ r_*`", and
  `rowFormLam lam` is the row form with functional `Λ`. `ℂ[X,z]` itself is not formalized.
- **F2. `lem:carryfree` (Lemma 5.1)** is stated on monomials (`carryFree`) and for chain expansions `u = Σ u_a h_a`,
  `v = Σ v_b h_b` (`carryFree_sum`), whose right side is the expansion of `Λ(ũṽ)`. The polynomials `eq:expansions`
  (5.1) appear as chain expansions `HasExp x col L` ("`z`-degree `≤ col`, `‖w‖₁ ≤ L`") with the paper's three bounds
  (`hasExp_gap`, `hasExp_copy`, `hasExp_recur`). The copy head is handled in the coordinates `φ_{r,i}` (not the
  paper's basis `J_r x_k`): the form is split as `β = β_K(J^*·, J^*·) + rest` (`pullForm`,
  `formNorm_le_of_copy_entries`), and `rest` has matrix `B` off the copy head and `0` on it. This replaces the paper's
  unitary change of basis.
- **F3. `lem:onegroup` (Lemma 5.2): shape predicate.** The grid is any `G` with `G.IsOneGroup U c Γ γ`; `max_m |ψ_m|`
  is any `Ψ` with `|ψ_m| ≤ Ψ` (`m < d`); `β_K = hankelForm G.isBlock ψ` (every balanced form on the block is of this
  kind, `IsBalanced.eq_hankelForm`).
- **F4. `lem:onegroup` (Lemma 5.2(iii)): crude count.** The norm bound uses `dim E = dP` in place of `2d²` (the factor
  multiplies `ρ^{−(P−d+1)}`, and `P` is chosen after everything else in it). The structural claim "`E_kl = 0` unless
  `c̄(k) + c̄(l) ≥ P`" is used inside the proof but not stated separately; what is stated is the entry bound `|B_kl| ≤
  w̄χ̄/(γρ^{P−d+1})` for all `k, l` not both in the copy head (`oneGroup_entry_le`), which covers `E`. See F13.
- **F5. `lem:onegroup` (Lemma 5.2(ii))** is split by coordinate type (`oneGroup_recur_vanish`: `c̄ = i + 1`;
  `oneGroup_gap_vanish`: `c̄ = i`). The copy coordinates have no (ii).
- **F9.** `subsec:gadgetform` (Section 5.3), with Lemmas 5.3, 5.4 and Prop 5.5, is in `Forms/Separation.lean`; see F10–F14.
- **F10. `𝒩_σ` and the identity `h_{r_σP+b} = s_σ ĥ^σ_b`.** (Lean's index is `g`.) `𝒩_g` (`SepParams.N g`) is a `Grid`
  on its own space `F = ℂ^{d×P}`, with `IsOneGroup (U_g) (c_g) u u²` (`N_isOneGroup`); `N` is `@[reducible]`, so `(Q.N
  g).E` is `F` for all three `g`. "Built on the coordinates of group `σ`" is realized by the isometry `ι_g : F → E`,
  `ι_g φ̂_{j,i} = φ_{gd+j,i}` (`iota`, `iota_phi`, `iota_J : ι_g J^{𝒩_g} = J_g`), and the paper's identity is
  `chain_eq_iota : h_{gd+j,i} = s_g ι_g ĥ^g_{j,i}` (induction on rows against `eq:gadget` (4.13), as in the paper).
  The paper's sentence "the `dP` chain vectors `ĥ^σ_b` form a basis of the span of the coordinates of group `σ`"
  becomes `phi_eq_iota_sum`: `φ_{gd+j,i} = ι_g Σ_b ŵ^g_{(j,i)b} ĥ^g_b` with `ŵ^g` the coordinates in `(Q.N
  g).chainBasis`. The symbol `χ^g` is defined as the row-form symbol of `𝒩_g` (`chiS`, `= c_g^{⌊k/P⌋} ψ_{⌊k/P⌋ + k mod
  P}`, `ψ` truncated at `d`), so `χ^±_{rP+b} = (±λ)^r ψ_{r+b}`; `omegaSym` is the paper's three-case definition
  `eq:omega` (5.3) of `χ` for every `m` (it vanishes for `m ≥ 3dP`, `omegaSym_eq_zero`). The block `(E, S, J_−e)` is
  `(E, S, h_{0,0})` of `Grid.isBlock_S` (`chain_zero_zero`).
- **F11. `lem:gadgetblocks` (Lemma 5.3): form of the statement.** In place of a block matrix "ordered by groups", the
  six blocks are stated as identities between bilinear forms on `F`: `β(ι_g ·, ι_{g'} ·)` equals the row form of
  `𝒩_−`, of `𝒩_+`, `s_+ M_1`, `ε M_2`, `0`, `0` for `(g,g') = (−,−), (+,+), (−,+), (−,0), (+,0), (0,0)`
  (`blockStructure`); the blocks below the diagonal follow from symmetry of `β` (`sepForm_symm`). `M_1`, `M_2` (`m1`,
  `m2`) are defined as bilinear forms through their matrices in the chain bases of `𝒩_−, 𝒩_+` (resp. `𝒩_−, 𝒩_0`):
  entries `χ^+_{a+b−dP}` if `a+b ≥ dP` (resp. `χ^+_{a+b}` if `a+b < dP`), else `0`. The paper's entry formulas `B_{kl}
  = β(φ_k, φ_l)`, `(M_1)_{kl} = Σ_{a+b≥dP} ŵ^−_{ka} ŵ^+_{lb} χ^+_{a+b−dP}`, `(M_2)_{kl}` are `blockStructure_entries`.
  "`M_1, M_2` do not depend on `ε`" is `m1_eps_indep`/`m2_eps_indep`: replacing `ε` in `Q` leaves `m1`, `m2`
  unchanged, by `rfl`. Lemma 5.3 needs no `P ≥ 2d`.
- **F12. `prop:gadgetform` (Proposition 5.5): proof route.** In place of the block matrix bound, `β(x,y)` is expanded
  through `x = Σ_g ι_g π_g x` (`sum_iota_piG`, `π_g = piG g` the coordinate map) as `β^−(x_−,y_−) + β^+(x_+,y_+) +
  s_+(M_1(x_−,y_+) + M_1(y_−,x_+)) + ε(M_2(x_−,y_0) + M_2(y_−,x_0))` (`sepForm_decomp`); with `Σ_g ‖π_g x‖² = ‖x‖²`
  (`sum_norm_sq_piG`) and Cauchy–Schwarz for two terms (`cs2`) this gives the paper's `‖B‖ ≤ max{‖B^−‖, ‖B^+‖} +
  s_+‖M_1‖ + ε‖M_2‖` (`formNorm_sepForm_le_blocks`; the paper's "pieces `((0,A),(A^⊤,0))` of norm `‖A‖`"). The bounds
  `‖M_i‖ ≤ dP w̄²χ̄` use the paper's count `dP` (Schur test, `formNorm_cross_le`) and the entry bound `|(M_i)_{kl}| ≤
  ‖ŵ_k‖₁‖ŵ_l‖₁χ̄ ≤ w̄²χ̄` (Lemma 2.4(c) across two grids, `cross_norm_apply_le`; `‖ŵ^σ_k‖₁ ≤ w̄` is `hasExp_N`,
  including `σ = 0`).
- **F13. `prop:gadgetform` (Proposition 5.5): statement (crude count).** The middle term is `dP · w̄χ̄/(u²ρ^{P−d+1})`,
  not `2d² · w̄χ̄/(u²ρ^{P−d+1})`: it comes from Lemma 5.2(iii) as formalized (F4). So the construction needs `P ρ^{−P}
  → 0` (not only `ρ^{−P} → 0`) when it picks `P^{(n)}`, which holds since `ρ > 1`. The `ε` term `ε(u³+1) dP w̄²χ̄` is
  the paper's. `max_m |ψ_m|` is any bound `Ψ` (as in F3), `χ̄ = λ^{d−1}Ψ` (`sepχ`), `w̄ = max{κ, (1+λ)/u, u^{−2}}`
  (`sepΛ`), and `β_K` is the Hankel form with symbol `ψ`. So Lean proves Lemma 5.2(iii), Proposition 5.5 and the
  condition `eq:S3` (7.2) with the count `dP` where the paper has `2d²`; for `P ≥ 2d` the Lean bound is the weaker
  one, and it is not the printed statement. The paragraph after Proposition 5.5 says that both counts are crude.
- **F14. Hypotheses.** `P ≥ 2d` (the standing assumption of Section 5.3) is an explicit hypothesis `hP` of
  `N_isOneGroup`, `lem:gadgetcompat` (Lemma 5.4) (`exactCompat`) and Prop 5.5 (`sepForm_formNorm_le`); the construction
  asks for it in (S2) (Gadget F7). Groups are `0, 1, 2 = −, +, 0` (Gadget F1).

## Grids (`InvSubset/Grid/`)

- **G1. Representation of a grid** (`Grid K`), `subsec:grids` (Section 4.1). `E = EuclideanSpace ℂ (Fin r_* × Fin c)`
  with `φ_{r,i}` the standard basis. Coordinates `phi r i` and chain vectors `chain r i` (= `h_{r,i}`) are total
  functions on `ℕ × ℕ`, equal to `0` outside `r < r_*, i < c`; so the paper's convention `h_{r_*,i} = 0` holds by
  definition. Heads and gap scales are indexed by `ℕ` (values at `r ≥ r_*` are ignored). The recursion `eq:rec` (4.1)
  sums over `j ∈ range (ℓ+1)` with `a.coeff j`.
- **G2. Copy heads.** A copy head is given by a linear isometry `U : K →ₗᵢ ℂ^d` and a scale `s`, and `J_r = place_r ∘
  U`, where `place_r` puts `ℂ^d` on the first `d` coordinates of row `r`. This is the paper's notion: since `dim K =
  d`, `U` is onto, so `J_r` maps `K` isometrically *onto* the head span; conversely every such `J_r` is `place_r ∘ U`
  with `U = place_r⁻¹ J_r`. The length of a copy head is `d` by definition. The field `head_zero` says that row 0 has
  a copy head; the paper also fixes its scale, `s_0 = 1`, which Lean asks only of `G`-group grids (`MGData.s_zero`).
  So `lem:coordinates` (Lemma 4.1) and `lem:lowpowers` (Lemma 4.2) are proved for a slightly larger class of grids.
- **G3. The comparison operator** is *defined* as `D = Σ_{copy heads} J_r t J_r^* + D_sh`, with `D_sh` the weighted
  truncated shift on the coordinates outside the copy heads (weight `1` on recursion heads, `ρ` on gaps, `0` on the
  last coordinate of each head and gap). That this is the paper's `D` is proved: `D_J` (`DJ_r = J_r t`),
  `D_phi_recur`, `D_phi_gap`.
- **G4. Chain basis** by spanning plus a dimension count (`basisOfTopLeSpanOfCardEqFinrank`). The paper argues by
  induction on rows modulo `E_{r−1}`; here no induction is needed, because each coordinate is directly a combination
  of chain vectors (gap: `φ = (γρ^i)⁻¹h`; recursion head: `Γφ_{r,i} = h_{r,i} − Σ_j a_j h_{r−1,i+j}`; copy head: `φ =
  J_r v`, `v = Σ_k ξ_k(v) t^k e`). These are the expansions (5.1) of the paper.
- **G5. `eq:SD` (4.6)** is proved through the exact identity `S − D = Σ_r rankOne r` (checked on the coordinate basis,
  using Lemma 4.1(a), which is also proved), then the triangle inequality. The paper states the decomposition in
  words. `bd` is literally the three-part sum `eq:boundary` (4.7), with `‖ξ_{d−1}‖` the operator norm of the
  coordinate functional on `K`.
- **G6. `lem:lowpowers` (Lemma 4.2), statement.** `B` may be *any* number with `1 + τ ≤ B` and `‖t^k‖ ≤ B` for `k <
  d`; the paper's `B` (the least such) is a special case, so the Lean statement implies the paper's. The hypothesis `τ
  ≤ 1` is kept although the proof does not use it. `eq:lowinter` (4.10) is stated with `∘L`; `Σ_{copy heads} J_r p(t)
  J_r^*` in `eq:lowcomp` (4.11) is `copyPart (aeval t p)`.
- **G7. `lem:lowpowers` (Lemma 4.2), proof route.** In place of "each of the spans of the heads and of the gaps
  reduces `D`", the proof uses `Q = Σ_{copy} J_r J_r^*` (an orthogonal projection) and the identities `D^k =
  copyPart(t^k) + D_sh^k (I − Q)`, `p(D) = copyPart(p(t)) + N_p(I − Q)` with `Q N_p (I − Q) = 0`, `‖N_p‖ ≤ Σ_k |p_k|
  ρ^k` (from `‖D_sh‖ ≤ ρ`). One orthogonal-sum lemma (`‖copyPart M + R‖ ≤ max(‖M‖, ‖R‖)` when `QR = RQ = 0`) then
  gives `‖D^k‖ ≤ B`, `eq:lownorm` (4.9) and (4.11). The estimate `‖S^k − D^k‖ ≤ 2kB²δ ≤ η` is the paper's induction on
  `S^k − D^k = Σ_{j<k} D^{k−1−j}(S − D)S^j`.

## Gadget: separation grids (`InvSubset/Gadget/`)

- **F1. Groups and grids**, `def:multigroup` (Definition 4.3) and `def:gadget` (Definition 4.5). A `G`-group grid is
  the record `MGData`; `MGData.grid` is the `Grid` with `r_* = Gd`, `c = P`, `ℓ = 1`, `γ_r = u² s_{⌊r/d⌋}`, a copy
  head in row `gd` (isometry `U g`, scale `s g`) and a recursion head of length `d − j` with polynomial `c_g z` and
  head scale `u s_g` in row `gd + j`, `j ≥ 1`. Groups are numbered `g = 0, …, G−1` (paper: `σ = 1, …, G`); for `𝒢_ε`
  (`SepParams.mg`) the groups `0, 1, 2` are the paper's `−, +, 0`, and `J_g = grid.J (g d) (U g)`. The conditions
  `eq:mg-scales` (4.12) are fields of `MGData` (`s_succ` is `s_{g+1} ≤ u · u² s_g`); `SepParams.mg` checks them for `c
  = (−λ, λ, 0)`, `s = (1, εu³, εu⁶)`. The isometries `U_−, U_+, U_0 : K → ℂ^d` are data of `SepParams` (any choice).
- **F2. Constants.** As in Lemma 4.2 (G6), `B` is any number with `1 + τ ≤ B` and `‖t^k‖ ≤ B` (`k < d`), and `ρ` is
  any number `> 1` with `ρ^d ≤ 1 + τ` (the paper's `ρ = (1+τ)^{1/d}` qualifies). So the Lean statements imply the
  paper's. `C_1, C_2, M_0` are the paper's (`MGData.C1`, `MGData.C2`, `MGData.M0`); they depend on `τ, λ, d, κ, κ'`
  only, not on `P` or `ε`.
- **F3. `lem:multigroup` (Lemma 4.4(a)) and `prop:gadget` (Proposition 4.6(a)).** "`J_σK` reduces `D`" is stated as `D
  J_g = J_g t` and `D^* J_g = J_g t^*` (`MGData.D_comp_Jg`, `MGData.adjoint_D_comp_Jg`). Nothing is said about `D` on
  the orthogonal complement of the copies. For the construction, `SepParams.D_comp_V`, `SepParams.D_mem_orth_range_V`,
  `SepParams.Vli` (towards (H1)) and `SepParams.W_V`, `SepParams.W_bessel` (these are (H3)) are provided.
- **F4. `lem:multigroup` (Lemma 4.4(c)), `tab:onerow` (Table 1).** `Y` is defined as `S^P ∘ P_A`, with `P_A` the
  coordinate projection onto the rows (2), (3), (6, `i ≥ d`) of Table 1 (`MGData.InA`); on each coordinate it agrees
  with the paper's third column. `‖Y‖ ≤ 1` comes from `S^P φ_a = w_a φ_{a↓}` with `0 ≤ w_a ≤ 1` on `A` and
  orthonormality. The bound on `X = S^P − Z_c − Y` splits `X = X Q_c + X(1 − Q_c)` with `Q_c = Σ_g J_g J_g^*`; the
  second part is bounded by the sum over the `Gd · d` coordinates with `i < d` (the paper counts `Gd(d−1)` and bounds
  by `Gd²` as well). The constant is exactly the paper's `(G/2) C_2 u`. Each row of Table 1 is a separate lemma
  (`SP_phi_2`, …, `SP_phi_7`, `SP_copy_le`). Lemma 4.4 (b), (c) are `MGData.lowPowers`, `MGData.longPower`.
- **F5. (F3) of the proof of `lem:multigroup` (Lemma 4.4)** is proved as `‖h_{r_σ+j,i}‖ ≤ s_σ (1+λ)^j (κ'+1)` for `i +
  j < d` (`norm_chain_head_le`), by induction on `j`; the paper's intermediate bound `s_σ(λ^jκ' + uΣ_{k<j}λ^k)` is not
  stated. Both give `‖h_{r_σ+j,0}‖ ≤ s_σ M_0`, which is what is used. The row-end bound proved is `≤ u⁴` in both cases
  (the paper: `u⁴` and `u⁷`); only `≤ u ≤ C_1u` is used.
- **F6. `prop:gadget` (Proposition 4.6(e)), proof route.** The inclusion `{g(S)v : g ∈ z²ℂ[z]} ⊇ ran S^{k+2}` is
  proved by a downward induction on `m`: `S^m h ∈ {g(S)v}` for all `m ≥ k+2` (`reach_algebra`, for an abstract block);
  the paper reads it off from the basis `(S^iv)_i` of `ran S^k`. The compactness step is adapted from formal-math
  (`reach_of_qual`; see `NOTICE`): an increasing cover by open sets `U_n = {(v,w) : ∃ admissible g, Re⟨g(S)v,w⟩ >
  1/(n+1)}`, in place of `μ = ½ min μ_{v_i,w_i}`. The paper's `Re⟨g(S)v, w⟩` is `(⟪w, g(S) v⟫_ℂ).re`, matching
  `HTower.H5`. `‖√2 J_∓^* ·‖` is `‖SepParams.Wm ·‖`, `‖SepParams.Wp ·‖`. (e) needs no part of `eq:u` (4.15).
- **F7. `prop:gadget` (Proposition 4.6), `P_0` and (d).** `P ≥ 2d` is not part of the proposition; the construction
  asks for `P_0^{(n)} ≥ max{2d_n, d_n+2}` in (S2). The bound `u ≤ 1/60` is proved as an extra (`SepParams.u_le`).
  `P_0` appears only through `M_0 ≤ u⁶ρ^{P_0−1}` and `P ≥ P_0` (`M0_le_of_le`). In (d), `split_of_facts` assumes
  exactly the facts the paper lists (the conclusions of (b) and (c)); `split` derives them from (4.15). The paper's
  case `d ≤ 2` (`p_± = 0`) is not needed, since `‖t²‖ ≤ B` holds for all `d` (`t² = 0` if `d ≤ 2`). `θ ≥ 0` suffices
  in `split_of_facts`. The polynomials of (d), (e) are stated as `X^2 ∣ g ∧ g.natDegree < 3dP ∧ l1 g ≤ … ∧ ‖aeval S g‖
  ≤ 1`, the format of `Tests`. `split_of_facts` raises `maxHeartbeats` to 400000 (elaboration time only).
- **F9. `lem:multigroup` (Lemma 4.4(b)) and `prop:gadget` (Proposition 4.6(b)): `eq:lowcomp` (4.11).** The two
  statements of the paper do not list (4.11); it is stated in `lem:lowpowers` (Lemma 4.2) only, and no proof of the
  paper uses it for a separation grid. The Lean statements still prove it, with the sum over all copy heads
  (`MGData.lowPowers`, `SepParams.lowPowers`, through `MGData.LowPowersConcl`), so they imply the paper's.

## Shared definitions (`InvSubset/IH/Common.lean`)

- **C1. `HoldsL`, the conditions (L1)–(L4) of `def:convstep` (Definition 3.1).** Stated for an operator `S` that need
  not be nilpotent, as at the start of `sec:conversion` (Section 6). The maxima in (L1) and (L3) are split into two
  fields each, and "degree at most `d`" is `natDegree ≤ d`. The block `(E, S, v)`, `c ≥ 1`, `ρ > 1` and `η > 0` are
  not part of it.
- **C2. `Level`** has no field for `‖e_n‖ = 1` or `β_n ≠ 0`; both are stated where they are needed.

## IH-1. The limit form with summable errors

`lem:limitform` (Lemma 2.5) with summable errors, in `InvSubset/IH/Forms/LimitApprox.lean`. It uses the helper
lemmas of `Forms/Limit.lean` (item R9), and its conventions (R9 (ii)–(iv)) are the same.

- **IH1.1. Statement** (`exists_limitForm_approx`; with `formNorm β_n ≤ M`: `exists_limitForm_approx_of_formNorm_le`).
  `Σ_{j≥n} ε_j` is `∑' j, ε (n + j)` and `Σ ε_n < ∞` is `Summable ε`. `ε_n ≥ 0` is not assumed, because it is not
  used.
- **IH1.3. Proof.** The paper's: `β(x,y) = lim_n β_n(ι_n^*x, ι_n^*y)` on all of `H`, and balance on all of `H` at
  once.

## IH-2. Towers

Files `InvSubset/IH/Tower/{Basic,Embed,Limit,ConvLevel,Hypercyclic}.lean`: `lem:testsconv` (Lemma 3.2),
`lem:convlevel` (Lemma 3.4), `thm:towers` (Theorem 3.5(a), (c)), and Theorem 3.5(d) from Theorem 3.5(b), the argument
`TowerCyclicity` (S11). The statements are the paper's, with the differences below.

- **IH2.1. `ConvData`, (H6) of `def:tower` (Definition 3.3).** `HTower` has (H1)–(H5) (S10); `ConvData α 𝔗` adds
  `q_n`, `c_n` and (H6). The two together are a tower of Definition 3.3. The maximum in (H6) is split into two fields,
  and `q_n`, `c_n` are dummies for `n ≢ 2 (mod 3)`. The targets of Theorem 3.5(d) are `QiTargets = {a + ib : a, b ∈
  ℚ[z]}` with value `≠ 0` at `1`. "Equals `q_n` for infinitely many `n`" is `{n | n % 3 = 2 ∧ q n = q}.Infinite`,
  since `q_n` exists only for `n ≡ 2`.
- **IH2.2. The embeddings, `eq:tw-iota` (3.2).** `ι_n` is built from orthonormal bases of the `K_n`, chosen
  recursively with `V_n b^n_j = b^{n+1}_j` for `j < d_n`, and `ι_n b^n_j = b_{j+1}`. The paper extends `ι_n` by a
  unitary on `K_{n+1} ⊖ V_nK_n`; the resulting `ι_n` are the same. Everything else is proved for any `ι_n` with (3.2)
  (`IsTowerEmbedding`).
- **IH2.3. Theorem 3.5(a).** (i) "The limit operator" is the predicate `IsLimitOp 𝔗 ι T`, the condition on `T` in
  `TowerCyclicity`. Existence, uniqueness and strong-* convergence are proved, and `eq:tw-transfer` (3.3) and
  `eq:tw-norm` (3.4) hold for every such `T`. (ii) What the paper proves for `T_n` and repeats for `T_n^*` ("In the
  same way", "The adjoints are treated in the same way") is stated once, for operators `A_n` on `K_n` with
  `‖A_{n+1}V_n − V_nA_n‖ ≤ η_{n+1}L`. The telescoping sum before `eq:tw-finite` (3.9) is an induction on `m`. (iii)
  The second half of `eq:tw-polylimit` (3.8) is the first half for the operators `T_m^*` and the polynomial with
  conjugated coefficients. (iv) The statement contains `BddAbove`, because Lean's supremum of an unbounded set is `0`.
- **IH2.4. Lemma 3.2, Lemma 3.4.** A conversion step (`def:convstep`, Definition 3.1) is two blocks and `HoldsL`. `c ≥
  1` and `θ ≤ 1` are not used in Lemmas 3.2 and 3.4, and not assumed; Lemma 3.2 does not use `θ > 0` either. Lemma 3.4
  is a conjunction in the form of the fields of `HTower` and `ConvData`, with `W_n^± = J^*`. In the paper `θ ∈ (0,1]`
  is the standing assumption on tests.
- **IH2.5. Theorem 3.5(d), proof route.** (i) `eq:tw-strong` (3.12), strong-* convergence `f(T)^{c_{n_j}} → q(T)`, is
  not stated. Lean proves what is used of it: `q(T)x` and `q(T)^*x` lie in the closures of the orbits of `x` under
  `f(T)` and `f(T)^*` (`ConvData.aeval_mem_closure_orbit`), from `eq:tw-conv` (3.5) and `eq:tw-convnorm` (3.6), by the
  same argument. (ii) Cyclicity for `T^*` is derived from cyclicity for `T` (`isCyclic_adjoint`: the orthogonal
  complement of a closed `T^*`-invariant subspace is `T`-invariant). In the paper it is the last sentence of
  `prop:cyclic` (Proposition 3.7), proved there from the inequality `Re⟨p(T)x, y⟩ > 0`. (iii) The approximation of
  polynomials by targets in `|·|₁` is the paper's (`exists_mem_QiTargets_near`).
- **IH2.6. `eq:tw-convnorm` (3.6)** is proved as printed. The proof gives `+ 1` in place of `+ 2`, in the paper and in
  Lean, and only finiteness is used.

## IH-3. The shift calculus

Files `InvSubset/IH/Shift/{Blaschke,Division,Pairing}.lean`; notation of `sec:conversion` (Section 6) and
`eq:cv-vartheta` (6.10). The statements are the paper's, with the differences below. The Lean
names `Sh`, `truncShift N` and `biSh` are the paper's `U`, `U_N` and `W`.

- **Sh1. Power series as sequences; `Θ(V)`.** `ℓ²` is `lp (fun _ : ℕ => ℂ) 2`, the paper's `𝟏` is `e0`, and `F(a)` is
  `⟪kvec a, F⟫_ℂ` with `kvec a = (ā^j)_j` (Mathlib's inner product is linear in the second variable). `Θ(V)`
  (`blaschkeProd z V`) is the product of the `Θ_{z_k}(V)`, as in the paper. `[Θ]_i` is *defined* as the `i`-th
  coordinate of `Θ(U)𝟏` (`theta z i`), not as a Taylor coefficient. The series `Θ(V) = Σ_n [Θ]_n V^n` and `Σ_n
  |[Θ]_n| < ∞` are not formalized: where the paper uses them, Lean uses `comp_blaschkeProd` (if `DV = WD`, then `D
  Θ(V) = Θ(W) D`). `Θ(U)F = ΘF` is the convolution formula `blaschkeProd_Sh_apply`.
- **Sh2. `eq:cv-vartheta` (6.10), proof route.** The paper bounds `|Θ|` on `|z| = 1/2` and uses Cauchy's estimates.
  Lean bounds `‖Θ(½ U)‖` by `eq:cv-blaschke` (6.4) and uses `2^{-i}[Θ]_i = [Θ(½ U)𝟏]_i`
  (`diagPow_comp_blaschkeProd`). The constant is the paper's. The factor `d` in (6.10) is not needed, since `Σ_{i<d}
  2^i < 2^d`; Lean keeps it.
- **Sh3. `eq:cv-division` (6.5)** is stated as an equivalence (`forall_inner_kvec_eq_zero_iff`). The converse is the
  remark `(ΘG)(z_k) = 0` in the proof of `lem:cv-Phi` (Lemma 6.1(d)). The proof is the paper's: the same quotient, and
  induction over the nodes.
- **Sh4. The pairing.** The paper defines `⟨FG, z^iΘ⟩` by the series `eq:cv-pairing` (6.6) and shows that it is the
  inner product `⟨x, W^iΘ(W)y⟩` in `ℓ²(ℤ)`. Lean *defines* `pair z i F G` as this inner product, and the series is not
  formalized. The proof of `eq:cv-pairingbound` (6.7) is the paper's. `pair_i(zF, G) = pair_i(F, zG)` and the
  symmetry, which the paper reads off from the series, are proved from the definition (`pair_Sh_left`, `pair_comm`).
  `thm:cv-modelform` (Theorem 6.3) uses nothing else about the pairing. `pair_single_single` (`⟨z^jz^k, z^iΘ⟩ =
  \overline{[Θ]_{j+k−i}}`, and `0` if `j + k < i`) agrees with (6.6).

## IH-4. The model

Files `InvSubset/IH/Model/{Space,Phi,Compression}.lean`; `subsec:cv-model` (Section 6.1) with `lem:cv-Phi`
(Lemma 6.1) and `prop:cv-model` (Proposition 6.2). The constants are the paper's.

- **IH4.1. Data.** What `sec:conversion` (Section 6) fixes at its beginning, `(K, t, e)`, `d`, `e_*`, `ρ`, is a
  structure `CVBlock K`; the weight `w` and the nodes are a structure `Model B` over it. Every block and every `ρ > 1`
  occur (`IsBlock.exists_cvBlock`). "`C_Υ` depends only on `(K,t)` and `ρ`" is then visible in the type of
  `CVBlock.CΥ`. The nodes satisfy `|ζ_k| < ρ`; since there are finitely many, this is the paper's `|ζ_k| ≤ ρ_1 < ρ`,
  and `ρ_1` is an argument of the bound `eq:cv-vartheta` (6.10) for `ϑ` (`Model.ϑ_le`), the only place where it is
  used. Polynomials of degree less than `d` with the norm of `ℓ²` are `EuclideanSpace ℂ (Fin d)`, so `Υ` is a
  continuous linear equivalence `K ≃L[ℂ] ℂ^d` and `‖Υ‖`, `‖Υ⁻¹‖` are operator norms. "`S_0` is diagonalizable with
  eigenvalues `ζ_k`" is "`E_0` has a basis `(v_k)` with `S_0v_k = ζ_kv_k`"; `Model.exists_unit_eigenvectors` has
  `‖v_k‖ = 1`, as `prop:cv-nilpotent` (Proposition 6.7) needs it.
- **IH4.2. `eq:cv-dualbasis` (6.1).** The paper proves it with a linear relation and deduces that `Υ` is injective.
  Lean proves first what is used: if `⟨t^i a, e_*⟩ = 0` for all `i < d`, then `a = 0`, because the last nonzero
  vector among `a, ta, t²a, …` lies in `ker t = ℂe_*` (`CVBlock.eq_zero_of_inner_es`). This is the injectivity of `Υ`,
  and (6.1) follows by taking the orthogonal complement.
- **IH4.3. `lem:cv-Phi` (Lemma 6.1(b), (c)), proof route.** For every `u ∈ 𝒲`, `𝒮^d u = 0 ⊕ wΦ_u` (`CVBlock.S_pow_d`).
  This is `eq:cv-Spowers` (6.14) for `j = d`, together with `𝒮^d(0 ⊕ x) = 0 ⊕ ρ^d U^d x`. So (b) is `𝒮^d(𝒮u) = 𝒮(𝒮^d
  u)`, and (c) is `ζ^d⟨u, h_ζ⟩ = ⟨𝒮^d u, h_ζ⟩ = wΦ_u(ζ/ρ)`. The paper computes both sides, with `eq:cv-Upsilont`
  (6.13) for (b). The paper states the identity in one sentence after `eq:cv-Phi` (6.11).
- **IH4.4. `prop:cv-model` (Proposition 6.2) and the size of `Δ`.** No part of the proposition assumes `Δ ≤ 1/2`, in
  the paper and in Lean. (a), the first estimate of (c) and the first part of (d) do not mention `Δ`. (b): the proof
  gives `‖a'‖ ≤ (Δ/2)‖a'‖ + (Δ/2)‖x'‖`, hence `‖a'‖ ≤ Δ‖x'‖` if `Δ ≤ 1`; if `Δ ≥ 1`, (b) is trivial. The second
  estimate of (c) follows from (b). The second part of (d) uses only `‖J − ȷ‖ ≤ 2Δ`, and holds with any `δ` in place
  of `2Δ`. `Δ ≤ 1/2` is needed first in Theorem 6.3(d), which states it.
- **IH4.5. Proposition 6.2(a), (c), proof route.** Lean reads the invariance of `E_0^⊥` under `𝒮` as `S_0P_{E_0} =
  P_{E_0}𝒮`, hence `p(S_0)P_{E_0} = P_{E_0}p(𝒮)` for every `p`; this gives the formula for `p(S_0)` in (a) and the
  first step of (c) at once. The paper has the formula from `p(S_0)^* = p(𝒮)^*|_{E_0}`. The eigenvectors of `S_0` are
  built as the basis dual to `(h_{ζ_k})`.

## IH-5. The form on the model

`thm:cv-modelform` (Theorem 6.3) in `InvSubset/IH/Model/Form.lean`. The constants are the paper's.

- **IH5.1. Statement.** (i) `ψ'` is a function `Fin d → ℂ`, whose norm in Lean is `max_{j<d} |ψ'_j|`; it is defined by
  `ψ'_j = β_K(Υ⁻¹(1), Υ⁻¹(z^j))`, the formula in the paper's proof of uniqueness. (ii) `ℒ` is defined for any numbers
  `ψ'_j`, and `β_𝒲`, `β̂` for any bilinear form `β_K`. So (b) does not use that `β_K` is balanced for `t`; this is
  used in the formula of (a), in (c) and in (d). (iii) "Bounded" has explicit constants: `d‖ψ'‖_∞(1 + ϑ)` for `ℒ`, as
  in the paper's proof, and this number times `max{‖Υ‖², ρ^{2d}/w²}` for `β_𝒲`.
- **IH5.2. Theorem 6.3(a), proof route.** The paper transports `β_K` to the algebra `ℂ[z]/(z^d)`. Lean stays in `K`:
  with `e' = Υ⁻¹(1)`, `eq:cv-Upsilont` (6.13) gives `t^j e' = ρ^j Υ⁻¹(z^j)` for `j < d` (`CVBlock.t_pow_Υinv_zero`),
  and balance gives `β_K(Υ⁻¹(z^i), Υ⁻¹(z^k)) = ρ^{-i-k}β_K(e', t^{i+k}e')`, which is `ψ'_{i+k}` if `i + k < d` and `0`
  otherwise. This is `lem:hankel` (Lemma 2.3(a)) for the block `(K, t, e')`, up to the powers of `ρ`
  (`CVBlock.ψ'_eq_symbolOf`). The formula is then checked on the basis `(Υ⁻¹(z^j))`.
- **IH5.3. `‖β̂‖ = ‖β_𝒲‖`** (`Model.formNorm_βhat_le_iff`). `formNorm` is defined for finite-dimensional spaces, so
  `‖β_𝒲‖` has no name in Lean. The statement is: for `C ≥ 0`, `‖β̂‖ ≤ C` if and only if `|β_𝒲(u,u')| ≤ C‖u‖‖u'‖` for
  all `u, u' ∈ 𝒲`.
- **IH5.4. Theorem 6.3(d)** (`Model.exists_isometry`). (i) `Ĵ` is given by an existence statement, from
  `exists_linearIsometry_near` (IH6.3); its proof constructs `Ĵ = A_0(A_0^*A_0)^{-1/2}`, but the statement does not
  say so. One `Ĵ` serves for all forms `β_K`, as in the paper. The last estimate is also proved for every isometry `J`
  with `‖J - A_0‖ ≤ Δ²` (`Model.norm_βhat_isometry_sub_le`), and does not need `Δ ≤ 1/2`. (ii) The paper derives `(1 -
  Δ²)I ≤ A_0^*A_0 ≤ I` from `‖P_{E_0^⊥}ȷa‖² ≤ Δ²‖a‖²`. Lean uses `⟨(I - A_0^*A_0)a, b⟩ = ⟨P_{E_0^⊥}ȷa, P_{E_0^⊥}ȷb⟩`,
  which gives `‖A_0^*A_0 - I‖ ≤ Δ²` at once.

## IH-6. Roots and nodes

`lem:cv-roots` (Lemma 6.4), in `InvSubset/IH/Nodes/Roots.lean`; the near-isometry lemma of IH-5, in
`InvSubset/IH/Util/NearIsometry.lean`; and `cor:cv-model` (Corollary 6.5), in `InvSubset/IH/Model/Nodes.lean`, with
`model_form`, the part of it that the proof of Theorem 6.8 uses. The constants of Corollary 6.5 are the paper's.

- **IH6.1. Lemma 6.4, statement** (`exists_many_roots`). The solutions are given as a `Finset ℂ` with at least `bc`
  elements. `α < 1/2` is not assumed, because it is not used. In the paper `α` is fixed in `(0, 1/2)` throughout.
- **IH6.2. Lemma 6.4, proof.** The proof is the paper's (implicit function theorem), with the same `Ψ` and the same
  constants, `b = r/(2π)` and `c_1 > 1/r`. The theorem enters in this form: the map `(ζ, x) ↦ (Ψ(ζ,x), x)` of `ℂ²` is
  strictly differentiable at `(1,0)` with a surjective derivative, so it maps neighborhoods of `(1,0)` onto
  neighborhoods of `(0,0)` (`HasStrictFDerivAt.map_nhds_eq_of_surj`). The branch of `log q` is `ζ ↦ Log(q(ζ)/q(1)) +
  Log q(1)`.
- **IH6.3. The near-isometry lemma** (`exists_linearIsometry_near`). The paper has no such statement; it makes the
  step twice, in `thm:cv-modelform` (Theorem 6.3(d)) and in Step (4b) of `thm:conversion-form` (Theorem 6.8). The
  proof is the paper's, `J = A(A^*A)^{-1/2}`, by the continuous functional calculus. For Theorem 6.3(d) the hypothesis
  is `‖A_0^*A_0 − I‖ ≤ Δ²`, which follows from `(1−Δ²)I ≤ A_0^*A_0 ≤ I`.
- **IH6.4. Corollary 6.5, statement** (`exists_model`). (i) The weight and the nodes are the data of a `Model B`
  (IH4.1), so "`w ∈ (0, ρ]`" and "distinct" are fields. The clauses that hold for every model are not repeated: `S_0`
  is diagonalizable with the `L = dim E_0` eigenvalues `ζ_k`, `‖S_0‖ ≤ M`, and `β̂` is balanced for `S_0`
  (`Model.exists_basis_eigenvectors`, `Model.finrank_E₀`, `Model.norm_S₀_le`, `Model.βhat_isBalanced`). (ii) "The
  isometry `Ĵ` of Theorem 6.3(d)" is an isometry `J` with `‖J - A_0‖ ≤ Δ²`, as in IH5.4. (iii) `α < 1/2` is a
  hypothesis and is not used. (iv) `K` is in `Type`. (v) `model_form` is the part that `thm:conversion-form` (Theorem
  6.8) uses, with unit eigenvectors in place of "diagonalizable".
- **IH6.5. "For all large `c`".** The paper lets `c → ∞`, so that `ϑ → 0` by `eq:cv-vartheta` (6.10). Lean has a lemma
  without limits (`CVBlock.exists_model_ϑ_le`): for every weight `w ∈ (0, ρ]`, every `κ > 0` and every `c_0` there are
  `c ≥ max{c_0, 1}` and a model of weight `w`, with nodes as in the corollary, such that `ϑ ≤ κ`. Each condition on
  `c` in the proof has the form `Aϑ ≤ b`, with `A ≥ 0` and `b > 0` independent of the nodes, and `κ` is the smallest
  of the five numbers `b/(A+1)`. With `D = C_Υ/w`, so that `Δ = Dϑ`, the conditions are `Dϑ ≤ 1/2`; `4DM^{d_*} max{1,
  |q|₁} ϑ ≤ η/2`; `d‖Υ⁻¹‖²ρ^{2d}w^{-2} ϑ ≤ δ`; `d‖Υ⁻¹‖²‖Υ‖²‖β_K‖ ϑ ≤ ε/2`; `2D(1+δ)‖β_K‖ ϑ ≤ ε/2`. The last one uses
  `Δ² ≤ Δ` and `‖β̂‖ ≤ (1+δ)‖β_K‖`. The case `β_K = 0` is not special.
- **IH6.6. Corollary 6.5, the weight.** `CVBlock.weight` is `eq:cv-weight` (6.16) as printed. That `‖Υ‖ > 0`, which
  the division needs, is `CVBlock.norm_Υ_pos`: `Υ` is injective and `K ≠ 0`. In the text this is implicit.
- **IH6.7. Corollary 6.5(ii), proof route.** The four estimates are proved for `deg p ≤ n`, with any `n` in place of
  `d_*`. Two steps are lemmas about any operators. `XJ - JT = X(J - A) + (XA - AT) - (J - A)T` gives the first two
  estimates (`norm_comp_sub_comp_le`, with `X = p(S_0)` or `p(S_0)^*`). If `J` is an isometry, `‖XJ - JT‖ ≤ C₁` and
  `‖Xu‖ ≤ C₂‖u‖` for `u ⊥ JK`, then `‖X - JTJ^*‖ ≤ C₁ + C₂` (`norm_sub_comp_adjoint_le`); this is the last estimate.
  `f(S_0)^c = q(S_0)` is `Model.aeval_S₀_congr`: polynomials that agree at the nodes have the same value at `S_0`.

## IH-7. The nilpotent replacement

`lem:cv-Nzeta` (Lemma 6.6) in `InvSubset/IH/Nilpotent/NZeta.lean` and `prop:cv-nilpotent` (Proposition 6.7) in
`InvSubset/IH/Nilpotent/Replace.lean`. The statements are the paper's, with the differences below.

- **IH7.1. The form `⟨x, 𝒞x'⟩`.** It is defined as the sum `Σ_j x_j x'_{N−1−j}` (`flipForm`), which is visibly
  bilinear, and `flipForm_eq_inner` identifies it with `⟨x, 𝒞x'⟩`. `|⟨y, u_0⟩|` is the modulus of the coordinate
  `y_0`, and `N^{−1/2}` is `(√N)⁻¹`.
- **IH7.2. Lemma 6.6(a), proof.** The paper writes `N_ζ = p_ζ(U_N)` and expands `p_ζ(U_N)^{N−1}`. Lean does not use
  `p_ζ`. With `V = (I − \bar b U_N)⁻¹`, which commutes with `U_N`, one has `U_N^{N−1}V = U_N^{N−1}` because
  `U_N^N = 0`; this gives both powers of `N_ζ`. The form is balanced for `U_N`, hence for `V` and for `N_ζ`
  (`IsBalanced.ringInverse`, `IsBalanced.mul`). `𝒞p(U_N)𝒞 = p(U_N)^*` is proved as stated
  (`flipC_aeval_truncShift_flipC`) and not used afterwards; what is used is `N_ζ^*𝒞 = 𝒞N_ζ`.
- **IH7.3. Lemma 6.6(c), the resolvent identity.** Lean proves `(I − \bar b U_N)(N_ζ − ζI) = |f(ζ)|(1 + \bar b
  ω)(U_N − z_0 I)` with the paper's `ω` and `z_0` (`exists_resolvent`). This is `eq:cv-resolvent` (6.21) multiplied
  by `I − \bar b U_N`, since `1 + \bar b ω = (1 − |b|²)/(1 − \bar b z_0)`. It follows from `N_ζ − ζI =
  |f(ζ)|(Θ_b(U_N) − ωI)`, that is from `eq:cv-phiseries` (6.18), so `eq:cv-z0` (6.20) and the use of `eq:cv-thetab`
  (6.19) for the number `z_0` are not needed; the constant `(1+|b|)/(1−|b|)` is the same.
- **IH7.4. Proposition 6.7, statement** (`exists_nilpotent_replacement`). (i) The invertible map `X` with `Xu_k = v_k`
  is an argument; `exists_eigenEquiv` proves that it exists when `L = dim E_0`. The hypothesis `L = dim E_0` is then
  not repeated, because `X` implies it. The reason is that `γ_0` and `N` in `eq:cv-gamma0` (6.23) depend on `X`. (ii)
  `max_k` is `⨆ k`, over `Fin L`; it is a maximum for `L ≥ 1`, and the case `L = 0` (`E_0 = 0`), where it is `0`, is
  allowed. (iii) `S_0 ⊕ Y` and `β̂ ⊕ β°` are `sumOp S₀ Y` and `sumForm β βG` on `WithLp 2 (E₀ × G)`. (iv) "Nilpotent"
  is `Q^N = 0`. (v) `G°` is in `Type`.
- **IH7.5. The constant in `eq:cv-3gamma0` (6.26).** Lean has `2γ_0` where the paper has `3γ_0` (`norm_sub_cutOp_le`).
  The first two entries are together the vector `N_ζy − ζy`, so `(N_ζ − (ζ ⊕ Y))x = ⟨x,y⟩(N_ζy − ζy) + ⟨x°, N_ζ^*y −
  \bar ζ y⟩y`, where `x°` is the component of `x` in `y^⊥`. `γ_0` keeps the paper's factor `3`, and the estimate is
  used with `3γ_0`. Nothing depends on the constant.
- **IH7.6. Proposition 6.7(ii), proof.** In place of `f(ζ_k ⊕ Y_k)^c = f(ζ_k)^c ⊕ f(Y_k)^c`, Lean uses that the
  inclusion of `y_k^⊥` intertwines `Y_k` and `ζ_k ⊕ Y_k` (`norm_aeval_compr_le`). The condition `N ≥ 2` of (6.23) is
  kept, but only `N ≥ 1` is used.

## IH-8. The conversion step

`thm:conversion-form` (Theorem 6.8) in `InvSubset/IH/ConvStep.lean`: `conversion_form`. What the proof uses of
`cor:cv-model` (Corollary 6.5) is `model_form`, in `InvSubset/IH/Model/Nodes.lean`. The proof is the paper's, Steps 0
to 5, with its constants.

- **IH8.1. Statement** (`conversion_form`). The new block and its form are a `Level` (C2), so "`(E,S,v)` is a block"
  and "`β` is balanced for `S`" are fields, and `dim E` is `B.d`. `θ` and `μ̄` pass through unchanged; Theorem 6.8
  does not mention them. `‖v‖ = 1` is stated, because `IsBlock` does not contain it. "Conversion step" is `HoldsL`
  (C1) with `1 ≤ c`, and `dim E ≥ max{d,c}` is two inequalities. `K` is in `Type`.
- **IH8.2. The choice of `N`.** In the paper `N ≥ c`, `eq:cv-Nc` (6.30), follows from `eq:cv-gamma0` (6.23) and `γ ≤
  1/3`. Lean chooses `N` with (6.23) and `N ≥ c`, which is possible because `N` is only bounded below.
- **IH8.3. The constants.** (i) Lean proves `eq:cv-eps1` (6.27) to be sufficient as printed. The proof also compiles
  with `20κ` in place of `36κ`: the largest demands are `20κε_1B_t` in (L2), `20κε_1C_q` in (L3), and `20κε_1 ≤ η/5`
  in Step 5, for which the bracket has to be at least `5`. (ii) `‖p(S_1)‖ ≤ M^d|p|₁` is used in place of
  `(M+1)^d|p|₁`. (iii) `κ ≥ 1`, noted after `eq:cv-constants` (6.2), is not used in this proof.
- **IH8.4. Proof route.** (i) Step (4c) is done in two halves. First (L1)–(L4) are proved for `(Q, J, c)` on `H`
  (`HoldsL.perturb`), then they are restricted to `E` with the same `η` (`HoldsL.restrict`). The second half contains
  the paper's three remarks: `eq:cv-restr` (6.32), `Jp(t)^*a ∈ E`, and that the adjoint of `J : K → E` is the
  restriction to `E` of the adjoint of `J : K → H`. The paper does both at once in each estimate; the estimates are
  the same. (ii) (6.32) is proved for every invariant subspace (`coe_aeval_restrict`, `adjoint_aeval_restrict`). (iii)
  Step 3 is a lemma about any `Y` with `‖Y‖ ≤ ρ` and `‖f(Y)^c‖ ≤ C_q + ε_1` (`HoldsL.directSum`). For (M4) the paper
  writes `f(S_1)^c = q(S_0) ⊕ f(Y)^c`; Lean uses (L4) for `f(S_0)^c` directly, so `f(S_0)^c = q(S_0)`, a clause of
  `model_form`, is not used. (iv) `dim E = N` is proved by showing that `v, Qv, …, Q^{N−1}v` is a basis of `E`
  (`isBlock_cyclicSpan`).

## IH-9. The construction

Files `InvSubset/IH/Construction/{Step,Next,Tower,Forms}.lean`: `lem:construction` (Lemma 7.1) and `lem:tower` (Lemma
7.2), for the construction of `subsec:construction` (Section 7.1), from `thm:conversion-form` (Theorem 6.8). The
choices (S1)–(S6), (C1), (C2) close with the constants proved.

- **IH9.1. One record for one step.** `HStep` has the conditions of `def:tower` (Definition 3.3) that relate level `n`
  to level `n+1`, with Lemma 7.1(b) and `‖β_{n+1}‖ ≤ (1+2^{−n})‖β_n‖`. The first sentence of Lemma 7.1 is an existence
  lemma for one level (`exists_next`), and the levels are defined by recursion with choice (`Params.lev`). The order
  of the choices, `tab:order` (Table 2), is the order of the quantifiers. What the text records about a level and the
  proofs do not use later is not in the record: the values of `λ_n`, `u_n`, `P^{(n)}`, `ε_n`, the formula `θ_{n+1} =
  2θ_n/λ_n` (only `θ_{n+1} ∈ (0,1]`), and the comparison operator `D`. `μ̄_n` is a number with `μ̄_{n+1} ≤ μ̄_n`, and
  `μ̄_{n+1} ≤ μ_{n+1}` if `n ≡ 0`; the text has the minimum, and the proof chooses it so.
- **IH9.2. The conditions `eq:S3` (7.2), `eq:S4` (7.3).** The text bounds the two errors by `(δ_n/2)‖β_n‖` and needs
  `β_n ≠ 0` for the choice of `P^{(n)}` and `ε_n`. Lean uses `|ψ_m| = |β_n(e_n, T_n^m e_n)| ≤ ‖β_n‖κ_n'` and chooses
  `P^{(n)}`, `ε_n` so that the errors with `κ_n'` in place of `max_m |ψ_m|` are at most `δ_n/2`. Multiplied by `‖β_n‖`
  this gives the bound of the text, for `β_n = 0` too. The count in (7.2) is `d_nP^{(n)}` in place of `2d_n²` (Forms
  F4), and `P^{(n)} ≥ 2d_n + 2` is imposed directly.
- **IH9.3. Values put equal to their upper bounds.** At a separation level `ν_{n+1} := 2^{−n−3}μ̄_n`, the bound in
  `eq:budget` (7.1), in place of the formula of (S1), which is proved to be at most this. In (C1), `η_{n+1} := τ_0
  2^{−n−1}`. The second sentence of (H4) is proved for partial sums (S10(v)); the proof gives `μ_{n_0+1}/8`, as the
  text does.
- **IH9.4. Theorem 6.8 is used in the form `conversion_form`** (IH8.1). The new block with its form is a `Level`.
  "Conversion step" (`def:convstep`, Definition 3.1) is `HoldsL` with `c ≥ 1`.
- **IH9.5. Data before the construction.** `Params` is `α ∈ (0,1/2)`, `τ_0 ∈ (0,1]` and polynomials `q_n` with `q_n(1)
  ≠ 0` for every `n`; the text chooses `q_n` only for `n ≡ 2 (mod 3)`, and the others are not used. The condition `1 +
  2τ_0 < (1−α)/α` is not used in Lemmas 7.1 and 7.2; it belongs to the proof of `thm:main` (Theorem 1.1).
- **IH9.6. The form of Lemma 7.2 and of the final statements.** Lemma 7.2 is an `HTower` (`Params.tower`) with a
  `ConvData` (`Params.convData`), see IH2.1. `exists_construction` states Lemmas 7.1 and 7.2 together for one tower;
  there the start `(ℂ, 0, 1)`, `β_0(a,b) = ab` appears as `d_0 = 1`, `T_0 = 0`, `‖e_0‖ = 1`, `β_0(e_0,e_0) = 1`
  (S10(ii)). `exists_tower_forms` is the part of it that the proof of Theorem 1.1 uses. (H2): Lean proves `d_{3k} ≥ k
  + 1` from `d_{n+1} ≥ 3d_n` at the separation levels.
- **IH9.7. The two numbers in the proof of Lemma 7.1.** `∏_{j<n}(1+2^{−j}) < 5` is proved without the exponential:
  `∏_{j<n+3}(1+2^{−j}) ≤ 5(1−2^{−n−2})` by induction, from `(1−x)(1+x/2) ≤ 1−x/2`. `eq:formsum` (7.4) is the paper's
  computation; the sum over `n ≡ 2` is the sum over all `n` of `formErr η n`, which is `0` for `n ≢ 2`. The lower
  bound `23/28` is the paper's proof, with `x_n = V_{n,0}e_0`.

## IH-10. The main theorem

`thm:main` (Theorem 1.1) in `InvSubset/IH/Main/Theorem.lean`: `mainTheorem_of_towerCyclicity : TowerCyclicity →
MainTheorem`. `Solution.mainTheorem : MainTheorem` (`Solution.lean`) puts in the proof of `TowerCyclicity` (IH-11).
The proof is that of `subsec:proofmain` (Section 7.2), in its order.

- **IH10.1. The argument.** `thm:towers` (Theorem 3.5(b)) enters as the argument `TowerCyclicity` (S11), and it is the
  only one. The statement is `MainTheorem` (S9).
- **IH10.2. (i) and (iii).** (i) `R` is a `ContinuousLinearEquiv`, obtained from "`f(T)` is a unit of `B(ℓ²)`", the
  Neumann series of the text (`exists_equiv_aeval_fPoly`, for any Banach space). (iii) The text evaluates `β` at `ι_0
  1`; in Lean `1 ∈ K_0 = ℂ` is `e_0`, with `‖e_0‖ = 1` and `β_0(e_0,e_0) = 1` (S10(ii), IH9.6). The errors at the
  separation and the conversion levels are the one sequence `formErr` (IH9.7). `‖β‖ ≤ 5` is proved, and only "bounded"
  is in the statement, as in the text (S9(ii)).
- **IH10.3. The consequences.** "`β` bounded, hence jointly continuous" (`continuous_of_bound`) is a step in Lean,
  because `lem:balanced` (Lemma 2.2) is about continuous forms; the text does not mention it. That `R` and `R⁻¹` do
  not satisfy the Hypercyclicity Criterion comes from `not_HC_of_balanced`, that is from "the criterion implies weak
  mixing", and not from [Bès–Peris 1999, Theorem 2.3] (S3). That `R⁻¹` is strongly hypercyclic is one direction of
  `isStronglyHypercyclic_iff`, whose proof is the argument of the text.
- **IH10.4. Not in the statement.** The proof in Section 7.2 also gives that `R⁻¹ ⊕ R⁻¹` has no cyclic vector ("so the
  same holds for `R⁻¹`"). Theorem 1.1 does not say so, and `MainTheorem` does not either.

## IH-11. Cyclic vectors

Files `InvSubset/IH/Cyclic/{Paths,Cyclic}.lean`: `eq:tw-contraction` (3.11), `lem:paths` (Lemma 3.6), `prop:cyclic`
(Proposition 3.7) and with it `thm:towers` (Theorem 3.5(b)), `towerCyclicity : TowerCyclicity`. The proof follows
`subsec:cyclic` (Section 3.4).

- **IH11.1. Sequences of signs.** `N = n_1 + k`, and `Signs k` is the type of sequences of length `k`: one point for
  `k = 0`, and pairs `(ω, σ)` for `k + 1`, where `σ` is the last entry (`true` is `+`). These are the pairs of the
  text's proof of Lemma 3.6. `avg 𝕜 k f` is `2^{−k} Σ_ω f(ω)`, and there are `2^k` sequences (`card_Signs`). `Wpath`
  is defined by `W_{(ω,σ)} = W_ω W_N^σ`; an example in the file shows the order of the factors for `k = 3`.
- **IH11.2. (3.11) and Lemma 3.6.** (i) (3.11) is proved with `w = 𝒞_n(A_+,A_−)v` in place of all `w`. Of the
  linearity of `𝒞_n` only the rule for differences is used (`Cavg_sub`). (ii) The two halves of Lemma 3.6(a) are two
  lemmas (`Wpath_Vmn`, `avg_norm_sq_le`). (iii) In (b) the sum of the `ν_j` runs over `n_1+1 ≤ j < n_1+k+1`. The
  induction is the text's.
- **IH11.3. An average in place of a count.** The text calls `ω` good if both distances are less than `1/4`, shows
  with Chebyshev's inequality that at least half of the sequences are good, and gets `Re⟨Cv,w⟩ ≥ μ/2`. Lean averages
  the inequality `Re⟨p_ω(T_{n_0+1})W_ωv, W_ωw⟩ ≥ μ(1 − 16‖W_ωv − V_{n_0}a‖² − 16‖W_ωw − V_{n_0}a'‖²)`
  (`exists_test_good`). It holds for good `ω` by (H5), because the bracket is at most `1`; for the other `ω` the left
  side is `0` and the bracket is at most `0`. The two averages are at most `1/64`, so the result is `μ(1 − 1/4 − 1/4)
  = μ/2`, the number of the text. The tests `p_ω` are the same.
- **IH11.4. The constant for (H5).** `‖W_{n_0}^±x‖ ≤ 3/8` for `‖x‖ ≤ 1/4` is used in place of `√2/4`, which avoids the
  square root. Then `‖W_{n_0}^−W_ωv‖ ≥ 7/8 − 3/8 = 1/2`, where the text has `> 1/2`; (H5) asks for `≥ 1/2`.
- **IH11.5. Passage to `T`.** The three-term identity and the constant `3` are the text's. The second sentence of (H4)
  is used for partial sums (S10(v)). Of `eq:tw-transfer` (3.3) only the first norm is needed. So the second norm in
  (H1) is not used for Proposition 3.7, neither for `T` nor for `T^*`; it is needed for the strong-* convergence and
  for Theorem 3.5(c), (d). The field `H1_adj` does not occur in the proof term.
- **IH11.6. Cyclic vectors.** A subspace is dense if its orthogonal complement is `0`; this is the text's argument
  with `M^⊥` for the span itself. The last sentence of Proposition 3.7 is `IsLimitOp.isCyclic`, for `T` and `T^*`
  together. The half for `T^*` comes from `isCyclic_adjoint` (IH2.5(ii)), and not from the inequality for the pair
  `(y,x)`.
- **IH11.7. How it is put together.** `mainTheorem_of_towerCyclicity` and `ConvData.hypercyclic` (Theorem 3.5(d)) have
  the argument `TowerCyclicity`, and `towerCyclicity` is put in for it in `Solution.lean`. So `Solution.mainTheorem`
  has no hypothesis.

## IH-12a. Appendix A: from witnesses to the criterion

The abstract part of `cor:bw-HC` (Corollary A.2), in `InvSubset/Dynamics/Witness.lean`: `satisfiesHC_of_witness` and
`exists_isHypercyclic_prodMap`.

- **IH12a.1. Two citations are proved.** The proof of Corollary A.2 cites [Grivaux 2019, Proposition 4.2] and
  [Bès–Peris 1999, Theorem 2.3]. Lean proves the first, and of the second only what the corollary needs: the criterion
  makes `T ⊕ T` hypercyclic. The converse is neither proved nor used (SA4). [Grivaux 2019, Proposition 4.2] is stated
  there without a proof, as a reformulation of a result of [Grivaux 2005, Proposition 4.1]; the paper cites the latter
  in `sec:intro` (Section 1). Condition (iv) of the latter follows from the witnesses in three lines
  (`exists_poly_of_witness`): if `a(T)x₀ ∈ U` and `b(T)x₀ ∈ V`, then for large `k` the vectors `Π_k(T)a(T)x₀ =
  a(T)Π_k(T)x₀` and `b(T)w_k` lie in `W`, and `Π_k(T)b(T)w_k = b(T)Π_k(T)w_k` lies in `V`.
- **IH12a.2. The route to the criterion.** [Grivaux 2005] goes from polynomials to powers `T^n` (Lean:
  `IsHypercyclic.exists_pow_of_poly`, the same argument), then to `T ⊕ T`, and the criterion comes from Bès–Peris.
  Lean obtains the criterion directly, by Baire's theorem in `X`: some hypercyclic `x` has, for every `k`, an `n ≥ k`
  and a vector `u` with `‖T^n x‖`, `‖u‖`, `‖T^n u − x‖ < 1/(k+1)`, and then `X₀ = Y₀ = {T^m x}` works. `T ⊕ T` comes
  after it, from `weaklyMixing_of_HC` and Baire's theorem in `X × X`.
- **IH12a.3. Hypotheses.** `X` is any complex Banach space; the paper has `ℓ²`. The sequences `Π_k`, `w_k` are given
  as "for every `ε > 0` there are `p` and `w`". Separability, which [Grivaux 2019] assumes, is not a hypothesis: a
  hypercyclic vector gives it. `satisfiesHC_of_witness` has `[Nontrivial X]`, for a space without isolated points; for
  `X = 0` the conclusion is trivial.

## IH-12b. Appendix A: the skew identity and the bookkeeping

Files `InvSubset/IH/Appendix/{Skew,Bookkeeping}.lean`: `lem:bw-skew` (Lemma A.4), and the two recursions, the
summation and "The factor `v_1|a_1|_ξ`" of the proof of `thm:bw-witness` (Theorem A.1).

- **IH12b.1. Lemma A.4, statement.** It is stated at a separation level `L : SepLevel 𝔗 n`, with `d_n ≥ 2`, and not
  for a block `(K,t,e)` alone; the proof uses only the grid, `P ≥ d+2`, `u > 0` and `λ > 0`. A vector of `ran T_n` is
  `p(T_n)e_n` with `deg p < d_n` and `p(0) = 0`, and `ξ_k(a)` is the coefficient `p_k`. The vectors `ϑ_−(a)`, `ϑ_+(a)`
  are `rowVec 1 p` and `rowVec (d_n+1) p`. The three identities are `g_Jm_vec` (with `J_−a + J_+a` for `√2 Va`),
  `g_Jp_vec`, `g_V_vec`; the norms are `norm_g_Jm_sub`, `norm_g_V_sub`.
- **IH12b.2. Lemma A.4, proof.** For `1 ≤ k < d` the second line of `eq:gadget` (4.13) with `j = 1` gives
  `g(S)h_{0,k}` and `g(S)h_{d,k}`; multiply by `ξ_k(a)` and add. This is the proof of the paper.
- **IH12b.3. The recursions.** Both are one lemma about operators `G_0, …, G_{k−1}` and vectors `q_0, …, q_k` of a
  normed space (`norm_prod_apply_sub_le`): if `‖G_jq_{j+1} − cq_j‖ ≤ δ_j`, then `‖G_0⋯G_{k−1}q_k − c^kq_0‖ ≤
  Σ_{j<k}|c|^{k−1−j}δ_jΠ_{i<j}L_i`, with `c = 1/√2` and with `c = √2`. The induction takes off the first operator,
  where the text goes down from `X_{k+1}` to `X_1`. Indices start at `0`. The paper has the two recursions separately.
- **IH12b.4. Inequality (ii).** Since `b_j ≤ b_j²`, `v̂_j²b_j ≤ v̂_j(v̂_jb_j²) ≤ v_j^{10}/126`. This is the estimate
  of the paper.
- **IH12b.5. The summation.** `v_j|a_j|_ξΠ_{i<j}L_i` decreases in `j`, and the same step serves `ã_j`, because
  `v̂_j^{−3} ≤ v_j^{−3}v̂_j^{−3}`. This is the argument of the paper.
- **IH12b.6. The constants `5` and `3`** are those of `eq:bw-v1` (A.3). The proof gives `7/2` and `7/4` in their
  place. Nothing depends on the constants.
- **IH12b.7. The factor `v_1|a_1|_ξ`.** Steps of three levels, with `z_m = u_m|V_{m,n_0}a_0|_ξ` for `m = n_0+3i`,
  `z_{m+3} ≤ u_m⁶z_m` and `z_{n_0} ≤ |a_0|_ξ`. This is the argument of the paper.

## IH-12c. Appendix A: scales and transport

Files `InvSubset/IH/Appendix/{Scales,Transport}.lean`: `eq:bw-scales` (A.1), `lem:bw-coord` (Lemma A.3(c), (d), (e)),
`lem:bw-hier` (Lemma A.5), `lem:bw-transport` (Lemma A.6), `lem:bw-omega` (Lemma A.7), and inequality (i) in the proof
of `thm:bw-witness` (Theorem A.1), all with the constants of the text.

- **IH12c.1. Lemma A.5.** The first assertion, `κ_m ≥ ½u_n^{−5}` for every level `m > n`, is stated as `1 ≤ 2u_n⁵κ_m`
  and for a separation level `m`, the only case that is used; `SepLevel.κ` is defined there. `u_n → 0` is stated along
  `n ≡ 0 (mod 3)` (`tendsto_uSeq`), as Theorem A.1 needs it. The proof is that of the text.
- **IH12c.2. Lemmas A.3(d) and A.6: one polynomial for a composite.** A vector with support in `[0,s)` is `q(T_n)e_n`
  with `deg q < s`. The text follows the supports through the levels, with the numbers `s_j`. Lean proves one
  statement about the whole composite (`exists_comp_poly`): there is a polynomial `Q` with `deg Q + d_{m_0} ≤ d_m` and
  `Φq(T_{m_0})e_{m_0} = (Qq)(T_m)e_m` for all `q` with `deg q < d_{m_0}`. Here `Q` is the product of `(1 +
  u_j^{−3}z^{N_j})/√2` over the separation levels `j` with `Φ_j = V_j`, and the bound for its degree is `N_j + d_j ≤
  2N_j = d_{j+1}`. Then `p(T_m)Φa = Φp(T_{m_0})a` says that `pQq = Qpq`, and Lemma A.6(b) uses this twice, for `Φ` and
  for `V_{M,m}`.
- **IH12c.3. Lemma A.7.** (i) The proof uses only that `n` and `n+1` are separation levels, and for the first identity
  only that `n` is one (it holds for every `a ∈ K_n`). The hypothesis `n ≥ 3` is not used: if `d_n = 1`, then `ran T_n
  = 0`. The hypotheses of the text are kept in the Lean statements, which IH-12d uses, although the proofs do not
  refer to them. (ii) The vector `y` is estimated for any coefficients `α`, `β` of the rows `0` and `d'`
  (`norm_X_pow_gap_le`), which treats `U_{n+1}` and `V_{n+1}` together. The orthogonality of the two rows is needed
  for the constant `2`: by the triangle inequality one gets `2ρ'^{d}`, which is larger than `2`.
- **IH12c.4. Inequality (i).** Since `B_{n+1} ≥ 1 + τ_{n+1}`, the maximum in `eq:tw-norm` (3.4) is at most
  `B_{n+1}|g_n|₁`, and `η̃_{n+1} ≤ 1 ≤ B_{n+1}`; so the proof gives `4u_n^{−3}B_{n+1}`. The statement has the constant
  `8` of the text.

## IH-12d. Appendix A: the witnesses and the corollary

Files `InvSubset/IH/Appendix/{Witness,Corollary}.lean`: `thm:bw-witness` (Theorem A.1), with the constants of the
text, and `cor:bw-HC` (Corollary A.2), `appendixA : AppendixA`. `Solution.appendixA : AppendixA` is the second of the
two claimed theorems.

- **IH12d.1. One family of vectors.** The text has the unit vectors `a_j`, `ã_j`, the isometries `Ψ_j`, `Ψ'_j` and the
  links `eq:bw-links` (A.2) between them. In Lean all vectors of the two recursions are values of one map: for a set
  `ω` of levels let `Z(ω) = ι_MΦa_0`, where `Φ : K_{n_0} → K_M` is the composite with `U_n` at the levels `n` in `ω`
  and `V_n` at the others. Then `Ψ_ja_j = Z({n_j,…,n_k})`, `Ψ'_jV_{n_j}a_j = Z({n_{j+1},…,n_k})`, `ι_{n_j}ã_j =
  Z({n_1,…,n_{j−1}})`, `ι_{n_j+1}J_jã_j = Z({n_1,…,n_j})`, and (A.2) says that equal sets give equal vectors. The
  first recursion fills the set `{n_1,…,n_k}` from its last element down, the second empties it in the same order.
- **IH12d.2. Inequality (iv)** is stated for every `ω` and every separation level `n ≡ 0 (mod 3)`, `n ≥ 3`
  (`norm_g_flip_true_le`, `norm_g_flip_false_le`): `‖g_n(T)Z(ω) − Z(ω ∪ {n})/√2‖ ≤ u_n|a|_ξ` if `n ∉ ω`, and
  `‖g_n(T)Z(ω) − √2Z(ω ∖ {n})‖ ≤ ½u_n|a|_ξ` if `n ∈ ω`, where `a` is the vector that the composite has reached at the
  level `n`. The estimate is that of the text, with `2u_n^{−6}u_{n+1}² ≤ (1/18)u_n⁴ ≤ ½u_n`. In the second one the
  text has an equality before `λ_n ≥ 2` is used.
- **IH12d.3. Indices.** The levels `n_1, …, n_k` are `n₁ + 3j` with `0 ≤ j < k`, and `M = n_1+3k` in place of `n_k+1`;
  the levels in between carry `V_n`, and `ι_MV_{M,m} = ι_m`. The sequences of the bookkeeping are defined for all `j`,
  also for `j ≥ k`.
- **IH12d.4. Hypotheses.** `k ≥ 1` is not used: for `k = 0` the theorem says `w = x_0`. It is kept in the statement,
  as in the text.
- **IH12d.5. Theorem A.1, last part.** `u_n → 0` is `tendsto_uSeq` (IH12c.1). "For every `ε > 0`" is
  `exists_witness_lt`, with `2^{−k/2} < ε/2` and `5u_{n_1−3}⁶|a_0|_ξ < ε/2` as in the text.
- **IH12d.6. Corollary A.2.** `n_0 = 3` and `a_0 = T_3e_3/‖T_3e_3‖`. The two citations are theorems (IH12a.1), and
  cyclicity of `x_0` is `towerCyclicity` (IH-11). The last sentence of the corollary is not formalized (SA3, SA4).
- **IH12d.7. The trusted files.** `Challenge.lean` imports `StatementAppendix` as well as `Statement`, and
  `comparator.json` names two theorems. So the trusted files are both of these. `Statement.lean` imports Mathlib
  alone.

## IH-13. The trusted files

The arrangement of the trusted files.

- **IH13.1. What is in which trusted file.** `Statement.lean` has `MainTheorem` and the definitions that it uses, and
  nothing else. `l1`, `IsBlock`, `Tests`, `unitVec`, `HTower` and `IsTowerEmbedding` are in `StatementAppendix.lean`,
  because `AppendixA` speaks of towers. The development imports them from there, also for the proof of Theorem 1.1,
  where the towers of `def:tower` (Definition 3.3) are a tool and not part of the claim.
