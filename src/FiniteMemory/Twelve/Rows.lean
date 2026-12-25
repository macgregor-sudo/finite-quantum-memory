module

public import FiniteMemory.Twelve.CodimensionTwo
public import FiniteMemory.Twelve.Spinor

/-!
Steps 6 to 8 of the proof of Theorem 6.9: for Hessian data of rank `j ≥ 2`,
`j + m ≥ 12`, and `j + m ≥ 14` for real data (Proposition 7.1).

`Spinor.spinorFacts` supplies the half-spin model with facts (i)–(iv) and `Codim.codimTwo`
supplies the inequality of step 7, called (I4) in `Rows.Inequalities`.
-/

@[expose] public section

namespace FiniteMemory.Twelve

/-- Complex case of the row count of Theorem 6.9: `j ≥ 2` forces `j + m ≥ 12`. -/
theorem rowsBound : RowsBound :=
  Rows.rowsBound_of_spinorFacts Spinor.spinorFacts Codim.codimTwo

/-- Real analogue (Proposition 7.1): `j ≥ 2` forces `j + m ≥ 14`. -/
theorem realRowsBound : RealRowsBound :=
  Rows.realRowsBound_of_spinorFacts Spinor.spinorFacts Codim.codimTwo

end FiniteMemory.Twelve
