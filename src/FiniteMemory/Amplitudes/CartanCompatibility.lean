module

public import FiniteMemory.Amplitudes.HermitianConstituent
public import FiniteMemory.Jordan.RepresentationExponential

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Amplitudes Module Set
open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem compatibleHermitian_of_candidate_symmetric (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (h : ∀ x, (J.representationCandidate hJ s x).IsSymmetric) : J.CompatibleHermitian s := by
  have hstar (x) : star (J.representationCandidate hJ s x) = J.representationCandidate hJ s x :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp (h x)
  let H : LieSubalgebra ℝ J.reducedStructureLie := {
    carrier := {Z | star (s Z) = s (J.reducedAdjoint Z)}
    zero_mem' := by
      have hz : J.reducedAdjoint 0 = 0 := Subtype.ext (map_zero J.traceAdjointLinear)
      simp [hz]
    add_mem' := by
      intro X Y hX hY
      have ha : J.reducedAdjoint (X+Y) = J.reducedAdjoint X + J.reducedAdjoint Y :=
        Subtype.ext (J.traceAdjoint_add _ _)
      simp only [Set.mem_ofPred_eq] at *
      rw [ha,map_add,map_add,star_add,hX,hY]
    smul_mem' := by
      intro t X hX
      have ha : J.reducedAdjoint (t • X) = t • J.reducedAdjoint X :=
        Subtype.ext (J.traceAdjoint_smul _ _)
      simp only [Set.mem_ofPred_eq] at *
      rw [ha,map_smul,map_smul,star_smul,star_trivial,hX]
    lie_mem' := by
      intro X Y hX hY
      have ha : J.reducedAdjoint ⁅X,Y⁆ = ⁅J.reducedAdjoint Y,J.reducedAdjoint X⁆ := by
        apply Subtype.ext
        change J.traceAdjoint (X.val * Y.val - Y.val * X.val) = _
        rw [show J.traceAdjoint (X.val * Y.val - Y.val * X.val) =
          J.traceAdjoint (X.val * Y.val) - J.traceAdjoint (Y.val * X.val) from
            map_sub J.traceAdjointLinear _ _,J.traceAdjoint_mul,J.traceAdjoint_mul]
        rfl
      simp only [Set.mem_ofPred_eq] at *
      rw [ha,s.map_lie,s.map_lie,Ring.lie_def,Ring.lie_def,star_sub,star_mul,star_mul,hX,hY] }
  have hc (x : E) : J.centeredMultiplication hJ x ∈ H := by
    let X := J.centeredMultiplication hJ x
    change star (s X) = s (J.reducedAdjoint X)
    have hx : J.reducedAdjoint X = X := Subtype.ext (J.traceAdjoint_multiplication _)
    rw [hx]
    have hh := hstar x
    rw [J.representationCandidate_apply,star_add,star_smul,star_smul,star_one] at hh
    simp only [star_trivial,add_left_inj] at hh
    have eq := congrArg (fun A : End ℂ V => (1/2:ℝ) • A) hh
    simpa [X,smul_smul] using eq
  have hall := J.reducedLie_le_of_contains_centered hJ (H.map J.reducedStructureLie.incl)
    (fun x => ⟨J.centeredMultiplication hJ x,hc x,rfl⟩)
  intro Z
  obtain ⟨Y,hY,he⟩ := hall Z.property
  exact (Subtype.ext he : Y=Z) ▸ hY

end FiniteMemory.Jordan.EuclideanJordanData
