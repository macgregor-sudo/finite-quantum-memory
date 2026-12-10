module

public import FiniteMemory.Jordan.EIVClassification

@[expose] public section
namespace FiniteMemory.Jordan.EIV

abbrev Marks := Fin 6 → ℤ

def markStep (A : Matrix (Fin 6) (Fin 6) ℤ) (c : Marks) (i : Fin 6) : Marks :=
  Function.update c i (c i - ∑ j,A j i*c j)

def markWalk (A : Matrix (Fin 6) (Fin 6) ℤ) (i : Fin 6) (w : List (Fin 6)) : Marks :=
  w.foldl (markStep A) (Pi.single i 1)

def eMarks : Marks := ![1,2,2,3,2,1]
def bMarks : Marks := ![1,2,2,2,2,2]
def cMarks : Marks := ![2,2,2,2,2,1]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem reflected_columns :
    markWalk (CartanMatrix.E 6) 5 [4,3,2,1,3,4,0,2,3,1] = eMarks ∧
    markWalk (CartanMatrix.B 6) 4 [5,3,4,2,3,1,2,0,1] = bMarks ∧
    markWalk (CartanMatrix.C 6) 5 [4,3,2,1,0] = cMarks := by
  decide

end FiniteMemory.Jordan.EIV
