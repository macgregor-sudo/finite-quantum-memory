module

public import Mathlib.Tactic

/-!
Step 8 of the proof of Theorem 6.9 (the size bound) and its real analogue in Proposition 7.1: the
finite case analysis, as arithmetic on natural numbers.

Variables named as in the paper: `j = dim P`, `ϱ = dim R`, `α = dim R_n` for `[n]` in a nonempty
Zariski-open set of null directions, `ν` the least `dim Ann ξ`. The greatest rank `μ` of a row `ξ`
and the labels (I1)–(I4) are names of this package (see `Rows.Inequalities`).
Inputs: `j ≥ 2`, `μ ≤ j`, `1 ≤ ν ≤ 5`, `μ ≤ 2^(4-ν)` (fact (iv), natural subtraction, so `μ ≤ 1`
when `ν ≥ 4`), (I1) `9 + α ≤ ϱ + ν`, (I2) `c ≤ α μ` with `c = 4` (complex) or `c = 8` (real),
(I4) `11 + α ≤ ϱ + ν` when `α, ν ≥ 2`. Conclusion `12 ≤ j + ϱ` (complex), `14 ≤ j + ϱ` (real).
-/

@[expose] public section

namespace FiniteMemory.Twelve

/-- Step 8 (complex): `12 ≤ j + ϱ`. -/
theorem cases_complex (j ϱ α μ ν : ℕ) (hj : 2 ≤ j) (hμj : μ ≤ j) (hν1 : 1 ≤ ν) (hν5 : ν ≤ 5)
    (hμν : μ ≤ 2 ^ (4 - ν)) (h1 : 9 + α ≤ ϱ + ν) (h2 : 4 ≤ α * μ)
    (h4 : 2 ≤ α → 2 ≤ ν → 11 + α ≤ ϱ + ν) : 12 ≤ j + ϱ := by
  interval_cases ν <;> simp at hμν <;> interval_cases μ <;> omega

/-- The real analogue in Proposition 7.1: with `8 ≤ α μ`, `14 ≤ j + ϱ`. -/
theorem cases_real (j ϱ α μ ν : ℕ) (hj : 2 ≤ j) (hμj : μ ≤ j) (hν1 : 1 ≤ ν) (hν5 : ν ≤ 5)
    (hμν : μ ≤ 2 ^ (4 - ν)) (h1 : 9 + α ≤ ϱ + ν) (h2 : 8 ≤ α * μ)
    (h4 : 2 ≤ α → 2 ≤ ν → 11 + α ≤ ϱ + ν) : 14 ≤ j + ϱ := by
  interval_cases ν <;> simp at hμν <;> interval_cases μ <;> omega

end FiniteMemory.Twelve
