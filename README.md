# Lean verification of "An invertible Hilbert space counterexample to the invariant subset problem which is not weakly mixing"

This is a self-contained Lean 4 project (Lean and Mathlib `v4.34.1`). "The paper" is the paper of that title by
David Walmsley. Its LaTeX source, `inverse_hyp.tex`, is not part of this project. The paper is cited by LaTeX label
and number, for example `thm:main` (Theorem 1.1).

## What is claimed

```lean
theorem Solution.mainTheorem : MainTheorem      -- Theorem 1.1
theorem Solution.appendixA   : AppendixA        -- Corollary A.2, without its last sentence
```

Both are proved with no `sorry`, no `axiom` of our own and no assumed input. They use only the three standard axioms of Lean:
`propext`, `Classical.choice` and `Quot.sound`.

- **`MainTheorem`** is `thm:main` (Theorem 1.1), for every `α` with `0 < α < 1/2`: an operator `T` on `ℓ²` with `‖T‖ ≤ 3`,
  such that `R = (1−α)I + αT` is invertible, every nonzero vector is hypercyclic for `R` and for `R*`, and `R` has a bounded
  balanced form `β ≠ 0`; and the consequences that the theorem lists. The Lean statement also has the bound
  `‖T‖ < (1−α)/α`, which the paper has in the proof and not in the theorem.
- **`AppendixA`** is `cor:bw-HC` (Corollary A.2): if the limit operator of a tower with (H1)–(H5), (B1) and (B2) is hypercyclic,
  then it satisfies the Hypercyclicity Criterion, and `T ⊕ T` is hypercyclic.

## What is not claimed

- The last sentence of Corollary A.2: that the operators constructed by Badea, Calderaro, Noor and Reis (arXiv:2612.17942v1,
  "BCNR" below) come from towers with (H1)–(H5), (B1) and (B2). This was checked by reading the preprint. Lean does not
  construct a tower with (B1) and (B2) either.
- The remarks, the questions, and what the paper says about the literature.

## What you have to trust, and what you have to read

A proof assistant checks that the proofs prove the statements. It does not check that the statements say what the paper says.
For that a person has to read these files; nothing else in the project matters for what is claimed.

| Read | For | Imports |
|---|---|---|
| `Statement.lean` | Theorem 1.1. Every definition in it is used in `MainTheorem` | Mathlib |
| `StatementAppendix.lean` | Corollary A.2: blocks, tests, towers, grids, (B1), (B2) | `Statement` |
| `Challenge.lean` | the two theorems with `sorry` in place of the proofs | both |

You also trust the kernel of Lean, and the definitions of Mathlib that these files use (`ℓ²` as `lp`, continuous linear maps, the
adjoint, density). `DEVIATIONS.md` lists every place where the form of a statement or the route of a proof differs from
the paper; its first two parts are about the statements.

## How to check it

Install [elan](https://github.com/leanprover/elan). Then, in the root folder of this project:

```
lake exe cache get      # compiled Mathlib; without it Mathlib is built from source, which takes hours
lake build
```

The build must end with `Build completed successfully`. Among its warnings, exactly two say `declaration uses 'sorry'`, both
for `Challenge.lean`, which states the theorems and which nothing imports. The other warnings are about deprecated names of
Mathlib, unused variables and unused `simp` arguments; they do not bear on what is proved. The axioms:

```
printf 'import Solution\n#print axioms Solution.mainTheorem\n#print axioms Solution.appendixA\n' | lake env lean --stdin
```

Both lines must show `[propext, Classical.choice, Quot.sound]` and nothing else.

`.github/workflows/ci.yml` runs these steps on GitHub: it checks that the word `sorry` occurs in `Challenge.lean` only,
builds the project, and compares the two lines of axioms with the line above.

**Comparator** ([leanprover/comparator](https://github.com/leanprover/comparator), here at its version `v4.34.0`) checks that `Solution.lean` proves exactly the
statements of `Challenge.lean`, that only the permitted axioms are used, and that the proofs are accepted by the Lean kernel and by the
independent kernel nanoda. The configuration is `comparator.json`. With `comparator`, `lean4export`, `landrun` and `nanoda_bin` installed as its
documentation describes:

```
lake env comparator comparator.json
```

It must end with "Your solution is okay!". If you do not trust the author of this project, follow the documentation of Comparator
on running it as an unprivileged user and before you build `Solution.lean`.

## Where things are

| Paper | Lean (under `InvSubset/`) |
|---|---|
| `sec:forms` (Section 2) | `Dynamics/{Balanced,Criterion}`, `Blocks/`, `Forms/Limit`, `IH/Forms/LimitApprox` |
| `sec:towers` (Section 3) | `IH/Tower/`, `IH/Cyclic/` |
| `sec:gadget` (Section 4) | `Grid/`, `Gadget/` |
| `sec:BM` (Section 5) | `Forms/{CarryFree,OneGroup,Separation}` |
| `sec:conversion` (Section 6) | `IH/Shift/`, `IH/Model/`, `IH/Nodes/`, `IH/Nilpotent/`, `IH/ConvStep` |
| `sec:proof` (Section 7) | `IH/Construction/`, `IH/Main/Theorem` |
| `app:bcnr` (Appendix A) | `IH/Appendix/`, `Dynamics/Witness` |

`InvSubset/Sanity.lean` and `InvSubset/IH/Appendix/Sanity.lean` are checks on the trusted definitions;
for example, that on `ℓ²` an operator `T` is weakly mixing, as `Statement.lean` defines it, if and only if `T ⊕ T` is
hypercyclic (`isWeaklyMixing_L2_iff`). Names such as IH9.3 or R7 in the comments are items of `DEVIATIONS.md`.

## How the comments quote the paper

Labels and numbers are those of the paper, and were checked against its LaTeX source. Each file begins with the
passages of the paper that it proves. These are excerpts: `[…]` marks an omission, a cross-reference in parentheses may
be left out, and the formulas are transcribed into Unicode.

Four objects have Lean names that are not the paper's letters:

| Lean | Paper |
|---|---|
| `Sh`, the shift on `ℓ²` | `U` (`sec:conversion`, Section 6) |
| `truncShift N`, the truncated shift on `ℂ^N` | `U_N` |
| `biSh`, the bilateral shift on `ℓ²(ℤ)` | `W` |
| `Grid.bd`, the boundary sum of a grid | `Σ_∂` (`sec:gadget`, Section 4) |

## Use of AI

The Lean development was written with the help of Claude (Anthropic), as the paper says in its paragraph
"AI disclosure". What Lean checks does not depend on who wrote the proofs; what the two statement files say has to be
read by a person, as described above.

## License

Copyright 2026 David Walmsley. Released under the Apache License, Version 2.0; see `LICENSE`. Part of
`InvSubset/Gadget/Reach.lean` is adapted from [anthropics/formal-math](https://github.com/anthropics/formal-math), which has the
same license; see `NOTICE`.
