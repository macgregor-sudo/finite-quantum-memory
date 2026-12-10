module

public import FiniteMemory.Amplitudes.AlbertCorner
public import FiniteMemory.Jordan.ConeGroupEquality
public import FiniteMemory.Jordan.StructureSemisimple
public import FiniteMemory.Tools.BlockCongruenceLie

@[expose] public section
noncomputable section
open FiniteMemory.Tools Module
open scoped Matrix Matrix.Norms.L2Operator Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace FiniteMemory.Amplitudes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local instance : CompleteSpace (V →L[ℝ] V) := FiniteDimensional.completeSpace ℝ _

def operatorTangentEquiv (K : Subgroup (End ℝ V)ˣ) :
    endLieAlgebra K ≃ₗ⁅ℝ⁆ operatorSubgroupLie (operatorGroup K) := by
  let e := ((End.toContinuousLinearMap (𝕜 := ℝ) V).toLieEquiv).trans
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm
  apply e.ofSubalgebras
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨e.symm x,show e (e.symm x) ∈ operatorSubgroupLie (operatorGroup K) by simpa using hx,
      e.apply_symm_apply x⟩

theorem operatorTangentEquiv_apply (K : Subgroup (End ℝ V)ˣ) (x : endLieAlgebra K) (v : V) :
    operatorSubgroupLieIncl (operatorGroup K) (operatorTangentEquiv K x) v = x.val v := by
  change (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V))
    ((TauCeti.Lie.unitsLieAlgebraLieEquiv (R := V →L[ℝ] V)).symm
      (End.toContinuousLinearMap (𝕜 := ℝ) V x.val)) v = _
  rw [LieEquiv.apply_symm_apply]
  rfl

end FiniteMemory.Amplitudes

namespace FiniteMemory.BlockCorner

open AlbertSequential FiniteMemory.Amplitudes

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)

theorem no_albert_groupCongruences {D : QuotientDatum d Glennie.Albert}
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (honto : ∀ g : operatorGroup Jordan.Native.data.coneGroup, ∃ a : C.algebraˣ,
      ∀ x : C.reachable D, ∃ y : C.reachable D,
        (∀ k, y.val k = a.val k * x.val k * (a.val k)ᴴ) ∧
          C.quotient S hF y = (g.val : Glennie.Albert →L[ℝ] Glennie.Albert) (C.quotient S hF x)) :
    False := by
  let : Nontrivial Glennie.Albert := ⟨⟨Jordan.Native.data.unit,0,Jordan.Native.isSimple.1⟩⟩
  let : LieAlgebra.HasTrivialRadical ℝ Jordan.Native.data.reducedStructureLie :=
    Jordan.Native.hasTrivialRadical_reducedStructureLie
  let J := Jordan.Native.data
  let G := operatorGroup J.coneGroup
  let e := (LieEquiv.ofEq J.reducedStructureLie (endLieAlgebra J.coneGroup)
    (congrArg SetLike.coe (J.endLieAlgebra_coneGroup_eq Jordan.Native.isSimple).symm)).trans
    (operatorTangentEquiv J.coneGroup)
  let : FiniteDimensional ℝ (operatorSubgroupLie G) := finiteDimensional_operatorSubgroupLie G
  let : LieAlgebra.IsKilling ℝ (operatorSubgroupLie G) := e.isKilling
  obtain ⟨r, _, hr⟩ := exists_traceZero_blockCongruenceLieLift C.blockSize (C.reachable D)
    (C.quotient S hF) G (isClosed_operatorGroup J.coneGroup J.coneGroup_isClosed) honto
  apply C.no_albert_matrixLieLift S hF (r.comp e.toLieHom)
  intro Z x
  obtain ⟨y,hy,hq⟩ := hr (e Z) x
  refine ⟨y,hy,hq.trans ?_⟩
  exact operatorTangentEquiv_apply J.coneGroup _ _

end FiniteMemory.BlockCorner
