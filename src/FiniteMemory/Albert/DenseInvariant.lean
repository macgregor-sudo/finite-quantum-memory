module

public import FiniteMemory.Albert.DenseMinimal

/-! In a Zariski-dense quasi-realization over a simple Euclidean Jordan algebra, the only subspaces
invariant under all letter operators are zero and the whole space. Density is Zariski density of
the group of units of the closed word monoid, the elements whose inverses also lie in the monoid. -/

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] {p : WordLaw A}

/-- A subspace preserved by every letter of a Zariski-dense quasi-realization is `⊥` or `⊤`. -/
theorem wordModel_invariant_eq_bot_or_top (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (M : LinearModel p E) (hdense : M.DenseWordUnitsIn b J.coneGroup) (W : Submodule ℝ E)
    (hW : ∀ a, Set.MapsTo (M.letter a) W W) : W = ⊥ ∨ W = ⊤ := by
  apply hJ.2 W
  apply J.invariantSubmodule_isIdeal hJ
  intro g hg
  refine mapsTo_submodule_of_mem_relativeZariskiClosure b W ?_ (hdense hg)
  intro r hr
  exact M.mapsTo_of_mem_closedWordSemigroup W.isClosed_of_finiteDimensional
    (fun c _ x hx => W.smul_mem c hx) hW hr.1.1

end FiniteMemory.Jordan.EuclideanJordanData
