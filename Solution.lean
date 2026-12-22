/-
Solution.lean — the proofs of the declarations of `Challenge.lean`, from the development.
Theorem 1.1 comes from two theorems: Theorem 1.1 from Theorem 3.5(b) (`InvSubset/IH/Main/Theorem.lean`), and
Theorem 3.5(b) (`InvSubset/IH/Cyclic/Cyclic.lean`). Corollary A.2 is `InvSubset/IH/Appendix/Corollary.lean`.
For the tool Comparator, with `comparator.json`.

Paper labels: `thm:main` (Theorem 1.1), `thm:towers` (Theorem 3.5(b)), `app:bcnr` (Appendix A),
`cor:bw-HC` (Corollary A.2).
-/
import Statement
import StatementAppendix
import InvSubset.IH.Appendix.Corollary
import InvSubset.IH.Cyclic.Cyclic
import InvSubset.IH.Main.Theorem

namespace Solution

open InvSubset

/-- **Theorem 1.1.** The statement is `InvSubset.MainTheorem` in `Statement.lean`. -/
theorem mainTheorem : MainTheorem :=
  mainTheorem_of_towerCyclicity towerCyclicity

/-- **Corollary A.2**, without its last sentence. The statement is `InvSubset.AppendixA` in
`StatementAppendix.lean`. -/
theorem appendixA : AppendixA :=
  InvSubset.appendixA

end Solution
