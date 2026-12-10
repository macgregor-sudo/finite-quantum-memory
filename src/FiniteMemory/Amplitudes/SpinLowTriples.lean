module

public import FiniteMemory.Amplitudes.SpinLowRank
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Root.AllGenerators

@[expose] public section
namespace FiniteMemory.Amplitudes
open TauCeti TauCeti.TypeDStd LieAlgebra.Orthogonal Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable (n : ℕ) (hn : 2 ≤ n)
abbrev OrthoMat (K : Type) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K

def splitIntDiagonal (v : Fin n → ℤ) : OrthoMat n ℤ := diagonal (Sum.elim v (-v))

def differenceInt (i j : Fin n) : OrthoMat n ℤ :=
  Matrix.single (.inl i) (.inl j) 1 - Matrix.single (.inr j) (.inr i) 1

def sumInt (i j : Fin n) : OrthoMat n ℤ :=
  Matrix.single (.inl i) (.inr j) 1 - Matrix.single (.inl j) (.inr i) 1

def negSumInt (i j : Fin n) : OrthoMat n ℤ :=
  Matrix.single (.inr i) (.inl j) 1 - Matrix.single (.inr j) (.inl i) 1

def forkIntCartan (i : Fin n) : OrthoMat n ℤ :=
  splitIntDiagonal n (if h : i.val+1 < n then Pi.single i 1 - Pi.single ⟨i.val+1,h⟩ 1
      else Pi.single ⟨n-2,by omega⟩ 1 + Pi.single ⟨n-1,by omega⟩ 1)

def forkIntRaise (i : Fin n) : OrthoMat n ℤ :=
  if h : i.val+1 < n then differenceInt n i ⟨i.val+1,h⟩
  else sumInt n ⟨n-2,by omega⟩ ⟨n-1,by omega⟩

def forkIntLower (i : Fin n) : OrthoMat n ℤ :=
  if h : i.val+1 < n then differenceInt n ⟨i.val+1,h⟩ i
  else negSumInt n ⟨n-1,by omega⟩ ⟨n-2,by omega⟩

def forkIntHeight : OrthoMat n ℤ := splitIntDiagonal n (fun i => (n-1-i.val : ℕ))

set_option maxHeartbeats 1500000 in
theorem forkInt_relations (h : n = 2 ∨ n = 3) (i : Fin n) :
    let H := forkIntCartan n hn i
    let E := forkIntRaise n hn i
    let F := forkIntLower n hn i
    let B := forkIntHeight n
    H ≠ 0 ∧ E * F - F * E = H ∧ H * E - E * H = E+E ∧ H * F - F * H = -(F+F) ∧
      B * E - E * B = E := by
  rcases h with rfl|rfl <;> revert i <;> decide +revert

def complexMat (n : ℕ) : OrthoMat n ℤ →+* OrthoMat n ℂ := (Int.castRingHom ℂ).mapMatrix

theorem intFork_complex_cartan (i : Fin n) :
    complexMat n (forkIntCartan n hn i) = (forkCoroot n hn i).val.val := by
  ext a b
  cases a <;> cases b <;> simp [complexMat,forkIntCartan,splitIntDiagonal,forkCoroot,
    typeDDiagonalMatrix_apply,Matrix.diagonal_apply,Pi.single_apply]
  all_goals split_ifs <;> simp_all [Pi.single_apply]

theorem intFork_complex_height :
    complexMat n (forkIntHeight n) = (spinHeightCartan n).val.val := by
  ext a b
  cases a <;> cases b <;> simp [complexMat,forkIntHeight,splitIntDiagonal,spinHeightCartan,
    spinHeight,typeDDiagonalMatrix_apply,Matrix.diagonal_apply] <;> split_ifs <;> simp_all

def forkRaise (i : Fin n) : typeD (Fin n) ℂ :=
  if h : i.val+1 < n then differenceRootGenerator i ⟨i.val+1,h⟩
  else sumRootGenerator ⟨n-2,by omega⟩ ⟨n-1,by omega⟩

def forkLower (i : Fin n) : typeD (Fin n) ℂ :=
  if h : i.val+1 < n then differenceRootGenerator ⟨i.val+1,h⟩ i
  else negSumRootGenerator ⟨n-1,by omega⟩ ⟨n-2,by omega⟩

theorem intFork_complex_raise (i : Fin n) :
    complexMat n (forkIntRaise n hn i) = (forkRaise n hn i).val := by
  unfold forkIntRaise forkRaise
  split_ifs
  · rw [val_differenceRootGenerator,differenceRootMatrix_eq_single_sub_single]
    ext a b
    simp [complexMat,differenceInt,Matrix.single_apply] <;> split_ifs <;> simp_all
  · rw [val_sumRootGenerator,sumRootMatrix_def]
    ext (a|a) (b|b) <;> simp [complexMat,sumInt,Matrix.single_apply] <;> split_ifs <;> simp_all

theorem intFork_complex_lower (i : Fin n) :
    complexMat n (forkIntLower n hn i) = (forkLower n hn i).val := by
  unfold forkIntLower forkLower
  split_ifs
  · rw [val_differenceRootGenerator,differenceRootMatrix_eq_single_sub_single]
    ext a b
    simp [complexMat,differenceInt,Matrix.single_apply] <;> split_ifs <;> simp_all
  · rw [val_negSumRootGenerator,negSumRootMatrix_def]
    ext (a|a) (b|b) <;> simp [complexMat,negSumInt,Matrix.single_apply] <;> split_ifs <;> simp_all

theorem fork_triple_positive (h : n = 2 ∨ n = 3) (i : Fin n) :
    IsSl2Triple (forkCoroot n hn i).val (forkRaise n hn i) (forkLower n hn i) ∧
      ⁅(spinHeightCartan n).val,forkRaise n hn i⁆ = forkRaise n hn i := by
  obtain ⟨hh,hef,hhe,hhf,hbe⟩ := forkInt_relations n hn h i
  have hinj : Function.Injective (complexMat n) := by
    intro A B e
    ext i j
    exact Int.cast_injective (α := ℂ) (congrFun (congrFun e i) j)
  have hz : (forkCoroot n hn i).val ≠ 0 := by
    intro he
    apply hh
    apply hinj
    rw [intFork_complex_cartan,he,map_zero]; rfl
  refine ⟨⟨hz,Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩,Subtype.ext ?_⟩
  all_goals simp only [LieSubalgebra.coe_bracket,LieRing.of_associative_ring_bracket,
    two_smul,AddMemClass.coe_add,NegMemClass.coe_neg]
  all_goals first
    | simpa only [map_sub,map_mul,intFork_complex_cartan,intFork_complex_lower,intFork_complex_raise] using congrArg (complexMat n) hef
    | simpa only [map_sub,map_mul,map_add,intFork_complex_cartan,intFork_complex_raise] using congrArg (complexMat n) hhe
    | simpa only [map_sub,map_mul,map_add,map_neg,intFork_complex_cartan,intFork_complex_lower] using congrArg (complexMat n) hhf
    | simpa only [map_sub,map_mul,intFork_complex_height,intFork_complex_raise] using congrArg (complexMat n) hbe

end
end FiniteMemory.Amplitudes
