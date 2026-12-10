module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The rational projection and integral restriction for the Bourbaki E₆ diagram
with black nodes 2–5. Identifying that diagram with a particular real Lie
algebra is a separate statement. -/

@[expose] public section
open Matrix
open scoped BigOperators

namespace FiniteMemory.Jordan.EIV

abbrev RootCoordinates := Fin 6 → ℚ

/-- Gram matrix of the six simple roots, each of squared length two. -/
def gram : Matrix (Fin 6) (Fin 6) ℚ := (CartanMatrix.E 6).map (fun z : ℤ => (z : ℚ))

def neighbors (A : Matrix (Fin 6) (Fin 6) ℤ) (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun j => A i j < 0

/-- A central vertex with the three arms of a compact D₄ forces exactly the
Bourbaki nodes 2, 3, 4, 5 in E₆. The two other 78-dimensional rank-six
classical candidates have at most two neighbors at each vertex. -/
theorem eiv_compact_subdiagram :
    (∀ i, 3 ≤ (neighbors (CartanMatrix.E 6) i).card ↔ i = 3) ∧
    neighbors (CartanMatrix.E 6) 3 = {1,2,4} ∧
    (∀ i, (neighbors (CartanMatrix.B 6) i).card ≤ 2) ∧
    (∀ i, (neighbors (CartanMatrix.C 6) i).card ≤ 2) := by decide

def whiteLeft : RootCoordinates := ![1, 1/2, 1, 1, 1/2, 0]
def whiteRight : RootCoordinates := ![0, 1/2, 1/2, 1, 1, 1]

private theorem gram_apply (x : RootCoordinates) :
    gram *ᵥ x = ![2*x 0-x 2, 2*x 1-x 3, -x 0+2*x 2-x 3,
      -x 1-x 2+2*x 3-x 4, -x 3+2*x 4-x 5, -x 4+2*x 5] := by
  funext i
  fin_cases i <;> norm_num [gram,CartanMatrix.E_six_eq,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,Matrix.map_apply] <;> ring

theorem white_pairings :
    gram *ᵥ whiteLeft = ![1,0,0,0,0,-1/2] ∧
    gram *ᵥ whiteRight = ![-1/2,0,0,0,0,1] := by
  constructor <;> rw [gram_apply] <;> funext i <;> fin_cases i <;>
    norm_num [whiteLeft, whiteRight]

theorem restricted_gram :
    whiteLeft ⬝ᵥ (gram *ᵥ whiteLeft) = 1 ∧
    whiteRight ⬝ᵥ (gram *ᵥ whiteRight) = 1 ∧
    whiteLeft ⬝ᵥ (gram *ᵥ whiteRight) = -1/2 := by
  rw [white_pairings.1, white_pairings.2]
  norm_num [whiteLeft,whiteRight,dotProduct,Fin.sum_univ_succ]

/-- An orthogonal projection preserves the two white coordinates and pairs to
zero with the four black simple roots. The former condition says that the
difference from the input lies in the span of the black roots. -/
def IsProjection (x y : RootCoordinates) : Prop :=
  y 0 = x 0 ∧ y 5 = x 5 ∧ ∀ i : Fin 4, (gram *ᵥ y) ⟨i.val + 1, by omega⟩ = 0

def projection (x : RootCoordinates) : RootCoordinates :=
  x 0 • whiteLeft + x 5 • whiteRight

theorem isProjection_iff (x y : RootCoordinates) : IsProjection x y ↔ y = projection x := by
  constructor
  · rintro ⟨h0,h5,h⟩
    simp_rw [gram_apply] at h
    have h1 : 2*y 1-y 3=0 := h 0
    have h2 : -y 0+2*y 2-y 3=0 := h 1
    have h3 : -y 1-y 2+2*y 3-y 4=0 := h 2
    have h4 : -y 3+2*y 4-y 5=0 := h 3
    funext i
    fin_cases i <;> norm_num [projection, whiteLeft, whiteRight, Fin.reduceFinMk] <;> linarith
  · rintro rfl
    refine ⟨by simp [projection,whiteLeft,whiteRight], by simp [projection,whiteLeft,whiteRight], ?_⟩
    intro i
    rw [projection, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      white_pairings.1, white_pairings.2]
    fin_cases i <;> simp

/-- The restrictions of the six fundamental dominant weights in Bourbaki order.
Coordinates of a fundamental weight are its pairings with simple coroots. -/
def fundamental : Fin 6 → ℕ × ℕ := ![(2,0),(1,1),(2,1),(2,2),(1,2),(0,2)]

theorem fundamental_coordinates (i : Fin 6) :
    ((fundamental i).1 : ℚ) = 2 * whiteLeft i ∧
    ((fundamental i).2 : ℚ) = 2 * whiteRight i := by
  fin_cases i <;> norm_num [fundamental,whiteLeft,whiteRight]

/-- Additive restriction of a dominant integral weight in fundamental coordinates. -/
def restrictDominant (c : Fin 6 → ℕ) : ℕ × ℕ :=
  (∑ i, c i * (fundamental i).1, ∑ i, c i * (fundamental i).2)

theorem restricted_total (c : Fin 6 → ℕ) :
    (restrictDominant c).1 + (restrictDominant c).2 =
      2*c 0 + 2*c 1 + 3*c 2 + 4*c 3 + 3*c 4 + 2*c 5 := by
  simp [restrictDominant, fundamental, Fin.sum_univ_succ]
  omega

theorem dominant_restriction_gap (c : Fin 6 → ℕ) (hc : c ≠ 0) :
    2 ≤ (restrictDominant c).1 + (restrictDominant c).2 := by
  rw [restricted_total]
  by_contra! h
  apply hc
  funext i
  fin_cases i <;> first
    | exact (show c 0 = 0 by omega)
    | exact (show c 1 = 0 by omega)
    | exact (show c 2 = 0 by omega)
    | exact (show c 3 = 0 by omega)
    | exact (show c 4 = 0 by omega)
    | exact (show c 5 = 0 by omega)

theorem no_dominant_restriction_of_total_one (c : Fin 6 → ℕ) :
    (restrictDominant c).1 + (restrictDominant c).2 ≠ 1 := by
  by_cases hc : c = 0
  · simp [hc, restrictDominant]
  · have := dominant_restriction_gap c hc
    omega

end FiniteMemory.Jordan.EIV
