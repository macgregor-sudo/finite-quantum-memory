module

public import FiniteMemory.Jordan.NativeSlots
public import GeneralEJALowRankClassification

/-! A concrete rank-two special EJA for the Peirce interfaces, using the
corner on two standard Albert frame atoms. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped RealInnerProductSpace BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

/-- The Peirce-one corner with its restricted product and inner form. -/
def corner (q : E) (hq : J.IsIdempotent q) : EuclideanJordanData (J.product.peirceOne q) where
  product :=
    { product := J.product.cornerProduct q hq
      unit := ⟨q, (J.product.mem_peirceOne q q).mpr hq⟩
      commutative x y := Subtype.ext (J.product.commutative x.val y.val)
      unit_left x := Subtype.ext ((J.product.mem_peirceOne q x.val).mp x.property)
      jordan_identity x y := Subtype.ext (J.product.jordan_identity x.val y.val) }
  associative_inner x y z := J.associative_inner x.val y.val z.val

theorem isAtom_in_corner {q : E} (hq : J.IsIdempotent q) {c : J.product.peirceOne q}
    (hc : J.IsAtom c.val) : (J.corner q hq).IsAtom c := by
  refine ⟨Subtype.ext hc.1, fun h => hc.2.1 (congrArg Subtype.val h), ?_⟩
  intro x y hx hy hxy hsum
  rcases hc.2.2 x.val y.val (congrArg Subtype.val hx) (congrArg Subtype.val hy)
    (congrArg Subtype.val hxy) (congrArg Subtype.val hsum) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

end FiniteMemory.Jordan.EuclideanJordanData

namespace FiniteMemory.Jordan.Native

def cornerUnit : Glennie.Albert := standardFrame.atom 0 + standardFrame.atom 1

theorem cornerUnit_idempotent : data.IsIdempotent cornerUnit := by
  change data.product.product cornerUnit cornerUnit = cornerUnit
  simp only [cornerUnit, map_add, LinearMap.add_apply, (standardFrame.isAtom 0).1,
    (standardFrame.isAtom 1).1, standardFrame.orthogonal 0 1 (by decide),
    standardFrame.orthogonal 1 0 (by decide), add_zero, zero_add]

def rankTwoCorner : EuclideanJordanData (data.product.peirceOne cornerUnit) :=
  data.corner cornerUnit cornerUnit_idempotent

def rankTwoCornerAtoms (i : Fin 2) : data.product.peirceOne cornerUnit :=
  ⟨standardFrame.atom (i.castLE (by decide)), by
    apply (data.product.mem_peirceOne cornerUnit _).mpr
    fin_cases i
    · change data.product.product cornerUnit (standardFrame.atom 0) = standardFrame.atom 0
      simp only [cornerUnit, map_add, LinearMap.add_apply, (standardFrame.isAtom 0).1,
        standardFrame.orthogonal 1 0 (by decide), add_zero]
    · change data.product.product cornerUnit (standardFrame.atom 1) = standardFrame.atom 1
      simp only [cornerUnit, map_add, LinearMap.add_apply, (standardFrame.isAtom 1).1,
        standardFrame.orthogonal 0 1 (by decide), zero_add]⟩

def rankTwoFrame : rankTwoCorner.Frame 2 where
  atom := rankTwoCornerAtoms
  isAtom i := data.isAtom_in_corner cornerUnit_idempotent (standardFrame.isAtom _)
  orthogonal i j hij := by
    apply Subtype.ext
    exact standardFrame.orthogonal _ _ fun h => hij (Fin.ext (congrArg (fun r : Fin 3 => r.val) h))
  sum_eq_unit := by
    apply Subtype.ext
    rw [Fin.sum_univ_two]
    rfl

theorem rankTwoCorner_rank : rankTwoCorner.rank = 2 :=
  (rankTwoCorner.frame_size_eq_rank rankTwoFrame).symm

theorem rankTwoCorner_special :
    ∃ d, Nonempty (FaithfulHermitianJordanEmbedding rankTwoCorner.product d) := by
  apply rankTwoCorner.product.faithfulHermitianEmbedding_of_rank_two rankTwoCorner.formallyReal
  rw [← rankTwoCorner.trace_eq_formal, rankTwoCorner.trace_unit, rankTwoCorner_rank]
  norm_num

theorem rankTwoFrame_slot_nonzero : rankTwoFrame.slot 0 1 ≠ ⊥ := by
  obtain ⟨z, hz, hz0⟩ := (standardFrame.slot 0 1).ne_bot_iff.mp (slot_nonzero 0 1 (by decide))
  have hzcorner : z ∈ data.product.peirceOne cornerUnit := by
    rw [data.product.mem_peirceOne, cornerUnit, map_add, LinearMap.add_apply,
      standardFrame.mul_atom_slot_left hz, standardFrame.mul_atom_slot_right hz]
    module
  refine (rankTwoFrame.slot 0 1).ne_bot_iff.mpr ⟨⟨z, hzcorner⟩, ?_, ?_⟩
  · apply (rankTwoFrame.mem_slot_iff (by decide)).mpr
    exact ⟨rankTwoCorner.mem_peirceSpace.mpr (Subtype.ext (standardFrame.mul_atom_slot_left hz)),
      rankTwoCorner.mem_peirceSpace.mpr (Subtype.ext (standardFrame.mul_atom_slot_right hz))⟩
  · exact fun h => hz0 (congrArg Subtype.val h)

theorem rankTwoCorner_simple : rankTwoCorner.IsSimple := by
  apply rankTwoFrame.simple_of_slots
  · intro h
    have ht := rankTwoCorner.trace_unit
    rw [h, map_zero, rankTwoCorner_rank] at ht
    norm_num at ht
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact rankTwoFrame_slot_nonzero
    · rw [rankTwoFrame.slot_comm]
      exact rankTwoFrame_slot_nonzero
    · exact (hij rfl).elim

end FiniteMemory.Jordan.Native
