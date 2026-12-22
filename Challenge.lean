/-
Challenge.lean — what is claimed: the two theorems with `sorry` in place of their proofs, for the tool
Comparator. This file imports `Statement` and `StatementAppendix` alone; `StatementAppendix`
imports `Statement` alone, and `Statement` imports Mathlib alone. Nothing imports this file. `Solution.lean`
proves the same declarations.
-/
import Statement
import StatementAppendix

namespace Solution

open InvSubset

/-- **Theorem 1.1.** The statement is `InvSubset.MainTheorem` in `Statement.lean`. -/
theorem mainTheorem : MainTheorem := by
  sorry

/-- **Corollary A.2**, without its last sentence. The statement is `InvSubset.AppendixA` in
`StatementAppendix.lean`. -/
theorem appendixA : AppendixA := by
  sorry

end Solution
