module

public import FiniteMemory.Albert.RationalFrames

/-! Generation from the three upper off-diagonal entries and the diagonal frame. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential
open AlbertSequential.FiveTest

private theorem add_diag (x y : Albert) (i : Fin 3) :
    (x + y).1 i = x.1 i + y.1 i := rfl
private theorem add_slot (x y : Albert) (i : Fin 3) :
    (x + y).2 i = x.2 i + y.2 i := rfl

theorem native_diagonal_slot_expansion (x : Albert) :
    x = x.1 0 • diagAtom 0 + x.1 1 • diagAtom 1 + x.1 2 • diagAtom 2 +
      slotElem01 (x.2 0) + slotElem02 (x.2 1) + slotElem12 (x.2 2) := by
  apply albert_ext'
  all_goals
    simp only [add_diag, add_slot, albert_smul_fst', albert_smul_snd']
    simp [diagAtom, slotElem01, slotElem02, slotElem12, upperSlot]

theorem all_mem_of_full_slots (B : NativeJordanSubalgebra)
    (hd : ∀ i, diagAtom i ∈ B.carrier)
    (h01 : ∀ a, slotElem01 a ∈ B.carrier)
    (h02 : ∀ a, slotElem02 a ∈ B.carrier)
    (h12 : ∀ a, slotElem12 a ∈ B.carrier) :
    ∀ x, x ∈ B.carrier := by
  intro x
  rw [native_diagonal_slot_expansion x]
  apply B.carrier.add_mem _ (h12 _)
  apply B.carrier.add_mem _ (h02 _)
  apply B.carrier.add_mem _ (h01 _)
  exact B.carrier.add_mem (B.carrier.add_mem (B.carrier.smul_mem _ (hd 0))
    (B.carrier.smul_mem _ (hd 1))) (B.carrier.smul_mem _ (hd 2))

/-- The octonions present in all three upper off-diagonal entries form a conjugation-closed
octonion subalgebra. Presence in any single entry is equivalent to membership. -/
theorem common_slot_subalgebra (B : NativeJordanSubalgebra)
    (hd : ∀ i, diagAtom i ∈ B.carrier)
    (h01 : slotElem01 octOne ∈ B.carrier)
    (h02 : slotElem02 octOne ∈ B.carrier)
    (h12 : slotElem12 octOne ∈ B.carrier) :
    ∃ A : OctSubalgebra, ∀ a : Octonion,
      (a ∈ A.carrier ↔ slotElem01 a ∈ B.carrier) ∧
      (a ∈ A.carrier ↔ slotElem02 a ∈ B.carrier) ∧
      (a ∈ A.carrier ↔ slotElem12 a ∈ B.carrier) := by
  exact ⟨slotSubalgebraOfJordanSubalgebra B (hd 0) (hd 1) (hd 2) h01 h02 h12, fun a =>
    ⟨mem_slotSubalgebra_iff_slotElem01 B (hd 0) (hd 1) (hd 2) h01 h02 h12 a,
      mem_slotSubalgebra_iff_slotElem02 B (hd 0) (hd 1) (hd 2) h01 h02 h12 a,
      mem_slotSubalgebra_iff_slotElem12 B (hd 0) (hd 1) (hd 2) h01 h02 h12 a⟩⟩

/-- If octonions common to the three upper off-diagonal entries generate the octonions, the
corresponding
unital Jordan subalgebra is the entire Albert algebra. -/
theorem albert_generated_by_octonion_slots (B : NativeJordanSubalgebra) (A : OctSubalgebra)
    (hd : ∀ i, diagAtom i ∈ B.carrier) (S : Set Octonion)
    (hs : ∀ a ∈ S, a ∈ A.carrier)
    (hg : (OctSubalgebra.generated S).carrier = ⊤)
    (hm : ∀ a ∈ A.carrier, slotElem01 a ∈ B.carrier ∧
      slotElem02 a ∈ B.carrier ∧ slotElem12 a ∈ B.carrier) :
    ∀ x : Albert, x ∈ B.carrier := by
  have hA := OctSubalgebra.generated_le S A hs
  rw [hg] at hA
  exact all_mem_of_full_slots B hd (fun a => (hm a (hA Submodule.mem_top)).1)
    (fun a => (hm a (hA Submodule.mem_top)).2.1)
    (fun a => (hm a (hA Submodule.mem_top)).2.2)

theorem all_mem_of_octonion_generators_in_slots (B : NativeJordanSubalgebra)
    (hd : ∀ i, diagAtom i ∈ B.carrier)
    (h01 : slotElem01 octOne ∈ B.carrier)
    (h12 : slotElem12 octOne ∈ B.carrier)
    (hi : slotElem01 octI ∈ B.carrier)
    (hj : slotElem12 octJ ∈ B.carrier)
    (hl : slotElem02 octL ∈ B.carrier) :
    ∀ x, x ∈ B.carrier := by
  have h02 := slotElem01_mem_02_of_mem h12 h01
  let A := slotSubalgebraOfJordanSubalgebra B (hd 0) (hd 1) (hd 2) h01 h02 h12
  have hA : (OctSubalgebra.generated {octOne, octI, octJ, octL}).carrier ≤ A.carrier := by
    apply OctSubalgebra.generated_le
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact A.one_mem
    · exact hi
    · exact (mem_slotSubalgebra_iff_slotElem12 B (hd 0) (hd 1) (hd 2) h01 h02 h12 _).mpr hj
    · exact (mem_slotSubalgebra_iff_slotElem02 B (hd 0) (hd 1) (hd 2) h01 h02 h12 _).mpr hl
  rw [octSubalgebra_generated_IJL_eq_top] at hA
  exact all_mem_of_full_slots B hd (fun a => hA Submodule.mem_top)
    (fun a => (mem_slotSubalgebra_iff_slotElem02 B (hd 0) (hd 1) (hd 2) h01 h02 h12 a).mp
      (hA Submodule.mem_top))
    (fun a => (mem_slotSubalgebra_iff_slotElem12 B (hd 0) (hd 1) (hd 2) h01 h02 h12 a).mp
      (hA Submodule.mem_top))

private theorem cancel_smul_mem (B : NativeJordanSubalgebra) {a : ℝ} (ha : a ≠ 0)
    {x : Albert} (h : a • x ∈ B.carrier) : x ∈ B.carrier := by
  have hs := B.carrier.smul_mem a⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hs

private theorem x_from_frame :
    rationalX = (5 : ℝ) • (rationalFrameX.atom 1 - rationalFrameX.atom 2) := by
  have h : rationalXCoordinates =
      ((spectralCoordinates rationalXCoordinates 5 1).sub
        (spectralCoordinates rationalXCoordinates 5 2)).smul 5 := by decide +kernel
  change castA rationalXCoordinates = (5 : ℝ) •
    (castA (spectralCoordinates rationalXCoordinates 5 1) -
      castA (spectralCoordinates rationalXCoordinates 5 2))
  have hc := congrArg castA h
  rwa [castA_smul, castA_sub, Rat.cast_ofNat] at hc

private theorem y_from_frame :
    rationalY = (3 : ℝ) • (rationalFrameY.atom 1 - rationalFrameY.atom 2) := by
  have h : rationalYCoordinates =
      ((spectralCoordinates rationalYCoordinates 3 1).sub
        (spectralCoordinates rationalYCoordinates 3 2)).smul 3 := by decide +kernel
  change castA rationalYCoordinates = (3 : ℝ) •
    (castA (spectralCoordinates rationalYCoordinates 3 1) -
      castA (spectralCoordinates rationalYCoordinates 3 2))
  have hc := congrArg castA h
  rwa [castA_smul, castA_sub, Rat.cast_ofNat] at hc

/-- The three specified rational frames generate the entire Albert algebra. -/
theorem rationalFrames_generate :
    GeneratesAlbert (fun a : Fin 3 × Fin 3 => (rationalFrames a.1).atom a.2) := by
  intro x B hB
  have hd (i : Fin 3) : diagAtom i ∈ B.carrier := hB (0, i)
  have hx : rationalX ∈ B.carrier := by
    rw [x_from_frame]
    exact B.carrier.smul_mem _ (B.carrier.sub_mem (hB (1, 1)) (hB (1, 2)))
  have hy : rationalY ∈ B.carrier := by
    rw [y_from_frame]
    exact B.carrier.smul_mem _ (B.carrier.sub_mem (hB (2, 1)) (hB (2, 2)))
  have hx01 := B.carrier.smul_mem (4 : ℝ) (B.product_mem _ (hd 0) _ (B.product_mem _ (hd 1) _ hx))
  have hx12 := B.carrier.smul_mem (4 : ℝ) (B.product_mem _ (hd 1) _ (B.product_mem _ (hd 2) _ hx))
  have hy01 := B.carrier.smul_mem (4 : ℝ) (B.product_mem _ (hd 0) _ (B.product_mem _ (hd 1) _ hy))
  have hy02 := B.carrier.smul_mem (4 : ℝ) (B.product_mem _ (hd 0) _ (B.product_mem _ (hd 2) _ hy))
  have hy12 := B.carrier.smul_mem (4 : ℝ) (B.product_mem _ (hd 1) _ (B.product_mem _ (hd 2) _ hy))
  rw [peirce01_extract] at hx01 hy01
  rw [peirce12_extract] at hx12 hy12
  rw [peirce02_extract] at hy02
  simp only [rationalX, rationalY, castA_o0, castA_o1, castA_o2, rationalXCoordinates,
    rationalYCoordinates, castO_smul, castO_one, castO_I, castO_J, castO_L, map_smul,
    Rat.cast_ofNat] at hx01 hx12 hy01 hy02 hy12
  exact all_mem_of_octonion_generators_in_slots B hd
    (cancel_smul_mem B (by norm_num : (3 : ℝ) ≠ 0) hx01)
    (cancel_smul_mem B (by norm_num : (4 : ℝ) ≠ 0) hx12)
    (cancel_smul_mem B (by norm_num : (2 : ℝ) ≠ 0) hy01)
    (cancel_smul_mem B (by norm_num : (2 : ℝ) ≠ 0) hy12) hy02 x

end FiniteMemory.Albert
