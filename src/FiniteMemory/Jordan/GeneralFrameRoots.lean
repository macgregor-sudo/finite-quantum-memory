module

public import FiniteMemory.Jordan.RestrictedRootSpaces
public import FiniteMemory.Jordan.TraceAdjoint

/-! The restricted root labels for any simple Euclidean Jordan algebra. -/

@[expose] public section
noncomputable section

open AlbertSequential Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)

local notation "L" => J.product.product

theorem double_bracket_multiplication (h x : E) :
    ⁅(2 : ℝ) • L h, ⁅(2 : ℝ) • L h, L x⁆⁆ =
      (4 : ℝ) • L (L (L h h) x - L h (L h x)) := by
  have hD : J.IsDerivation ⁅L h, L x⁆ := J.innerDerivation_mem h x
  have hDh : ⁅L h, L x⁆ h = L h (L h x) - L (L h h) x := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, J.product.commutative x]
  rw [smul_lie, smul_lie, lie_smul, smul_smul, ← lie_skew (L h) ⁅L h, L x⁆, J.derivation_commutator hD,
    hDh, ← map_neg, neg_sub]
  norm_num

theorem traceAdjoint_lie (A B : End ℝ E) :
    J.traceAdjoint ⁅A, B⁆ = -⁅J.traceAdjoint A, J.traceAdjoint B⁆ := by
  change J.traceAdjointLinear (A * B - B * A) = _
  rw [map_sub]
  change J.traceAdjoint (A * B) - J.traceAdjoint (B * A) = _
  rw [J.traceAdjoint_mul, J.traceAdjoint_mul, Ring.lie_def, neg_sub]

namespace Frame

variable {J} {n : ℕ} (F : J.Frame n)

private def peirceDifference (a : SplitDiagonal n) : End ℝ E :=
  (4 : ℝ) • (L (L (F.diagonal a.val) (F.diagonal a.val)) - L (F.diagonal a.val) * L (F.diagonal a.val))

private theorem traceAdjoint_peirceDifference (a : SplitDiagonal n) :
    J.traceAdjoint (F.peirceDifference a) = F.peirceDifference a := by
  change J.traceAdjointLinear ((4 : ℝ) •
    (L (L (F.diagonal a.val) (F.diagonal a.val)) - L (F.diagonal a.val) * L (F.diagonal a.val))) = _
  rw [map_smul, map_sub]
  simp only [traceAdjointLinear, LinearMap.coe_mk, AddHom.coe_mk, J.traceAdjoint_mul,
    J.traceAdjoint_multiplication, peirceDifference]

private theorem peirceDifference_atom (a : SplitDiagonal n) (i : Fin n) :
    F.peirceDifference a (F.atom i) = 0 := by
  simp only [peirceDifference, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    F.diagonal_square, F.mul_diagonal_atom, map_smul, smul_smul, pow_two, sub_self, smul_zero]

private theorem peirceDifference_slot (a : SplitDiagonal n) {i j : Fin n} (hij : i ≠ j)
    {y : E} (hy : y ∈ F.slot i j) :
    F.peirceDifference a y = (differenceWeight i j a) ^ 2 • y := by
  have he : differenceWeight i j a = a.val i - a.val j := rfl
  simp only [peirceDifference, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    F.diagonal_square, F.mul_diagonal_slot _ hij hy, map_smul, smul_smul, he]
  module

private theorem exists_nonzero_peirceDifference_eigenvector {β : SplitDiagonal n →ₗ[ℝ] ℝ} (hβ : β ≠ 0)
    {Z : J.reducedStructureLie} (hZ : Z ∈ F.restrictedWeightSpace β) (hZ0 : Z ≠ 0) :
    ∃ x : E, x ≠ 0 ∧ ∀ a : SplitDiagonal n, F.peirceDifference a x = (β a) ^ 2 • x := by
  obtain ⟨D, x, hD, _, hdec⟩ := J.mem_reducedStructureLie.mp Z.property
  have hplus : Z.val + J.traceAdjoint Z.val = (2 : ℝ) • L x := by
    rw [hdec, J.traceAdjoint_add, J.traceAdjoint_derivation hD, J.traceAdjoint_multiplication]
    module
  have hr (a : SplitDiagonal n) : ⁅(2 : ℝ) • L (F.diagonal a.val), Z.val⁆ = β a • Z.val :=
    congrArg Subtype.val ((F.mem_restrictedWeightSpace β).mp hZ a)
  have hrAdj (a : SplitDiagonal n) :
      ⁅(2 : ℝ) • L (F.diagonal a.val), J.traceAdjoint Z.val⁆ = -(β a) • J.traceAdjoint Z.val := by
    have h := congrArg J.traceAdjoint (hr a)
    rw [J.traceAdjoint_lie, J.traceAdjoint_smul, J.traceAdjoint_multiplication,
      J.traceAdjoint_smul] at h
    rw [neg_smul, ← h, neg_neg]
  have hx : x ≠ 0 := by
    intro hx
    have hadj : J.traceAdjoint Z.val = -Z.val := by
      rw [hx, map_zero, smul_zero] at hplus
      exact eq_neg_of_add_eq_zero_right hplus
    obtain ⟨a, ha⟩ : ∃ a, β a ≠ 0 := by
      by_contra! h
      apply hβ
      ext a
      exact h a
    have he := hrAdj a
    rw [hadj, lie_neg, hr, neg_smul, smul_neg, neg_neg] at he
    have hn : Z.val ≠ 0 := fun h => hZ0 (Subtype.ext h)
    have h0 : (-(2 * β a)) • Z.val = 0 := by
      linear_combination (norm := module) he
    exact (smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero ha)) hn) h0
  refine ⟨x, hx, fun a => ?_⟩
  let H : End ℝ E := (2 : ℝ) • L (F.diagonal a.val)
  have hh : ⁅H, ⁅H, Z.val + J.traceAdjoint Z.val⁆⁆ = (β a)^2 • (Z.val + J.traceAdjoint Z.val) := by
    change ⁅(2 : ℝ) • L (F.diagonal a.val), ⁅(2 : ℝ) • L (F.diagonal a.val), _⁆⁆ = _
    simp only [lie_add, lie_smul, hr, hrAdj, smul_smul, pow_two, neg_mul_neg]
    rw [smul_add]
  rw [hplus, lie_smul, lie_smul, smul_comm ((β a)^2) (2 : ℝ)] at hh
  have he : ⁅H, ⁅H, L x⁆⁆ = (β a)^2 • L x :=
    smul_right_injective (End ℝ E) (by norm_num : (2 : ℝ) ≠ 0) hh
  have h := LinearMap.congr_fun he J.unit
  change ⁅(2 : ℝ) • L (F.diagonal a.val), ⁅(2 : ℝ) • L (F.diagonal a.val), L x⁆⁆ J.unit = _ at h
  rw [J.double_bracket_multiplication] at h
  simpa only [LinearMap.smul_apply, J.product.commutative _ J.unit, J.product.unit_left,
    peirceDifference, LinearMap.sub_apply, mul_apply_eq_comp] using h

theorem differenceWeight_reverse (i j : Fin n) : differenceWeight j i = -differenceWeight i j := by
  ext a
  change a.val j - a.val i = -(a.val i - a.val j)
  ring

private theorem eq_or_eq_neg_of_forall_sq_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β γ : V →ₗ[ℝ] ℝ) (h : ∀ a, (β a)^2 = (γ a)^2) : β = γ ∨ β = -γ := by
  by_cases he : β = γ
  · exact Or.inl he
  right
  obtain ⟨a, ha⟩ : ∃ a, β a ≠ γ a := by
    by_contra! hh
    exact he (LinearMap.ext hh)
  have hprod (c : V) : (β c - γ c) * (β c + γ c) = 0 := by nlinarith only [h c]
  have hu : β a + γ a = 0 := (mul_eq_zero.mp (hprod a)).resolve_left (sub_ne_zero.mpr ha)
  ext b
  change β b = -γ b
  by_contra hb
  have hbu : β b + γ b ≠ 0 := fun h => hb (eq_neg_of_add_eq_zero_left h)
  have hbd : β b - γ b = 0 := (mul_eq_zero.mp (hprod b)).resolve_right hbu
  have hsum := hprod (a + b)
  simp only [map_add] at hsum
  rw [show β a + β b - (γ a + γ b) = β a - γ a by linarith,
    show β a + β b + (γ a + γ b) = β b + γ b by linarith] at hsum
  exact (mul_ne_zero (sub_ne_zero.mpr ha) hbu) hsum

private theorem pair_peirceDifference (a : SplitDiagonal n) (x y : E) :
    J.traceForm (F.peirceDifference a x) y = J.traceForm x (F.peirceDifference a y) := by
  have h := J.traceAdjoint_pair (F.peirceDifference a) x y
  rw [F.traceAdjoint_peirceDifference] at h
  exact h

/-- The nonzero restricted weights of a simple EJA are exactly the ordered frame differences. -/
theorem restrictedWeightSpace_ne_bot_iff_exists_differenceWeight (hJ : J.IsSimple)
    {β : SplitDiagonal n →ₗ[ℝ] ℝ} (hβ : β ≠ 0) :
    F.restrictedWeightSpace β ≠ ⊥ ↔ ∃ i j : Fin n, i ≠ j ∧ β = differenceWeight i j := by
  constructor
  · intro hspace
    obtain ⟨Z, hZ, hZ0⟩ := (F.restrictedWeightSpace β).ne_bot_iff.mp hspace
    obtain ⟨x, hx, hxEig⟩ := F.exists_nonzero_peirceDifference_eigenvector hβ hZ hZ0
    by_contra! h
    let B := J.traceBilinForm x
    obtain ⟨a, ha⟩ : ∃ a, β a ≠ 0 := by
      by_contra! he
      exact hβ (LinearMap.ext he)
    have htop : (⊤ : Submodule ℝ E) ≤ B.ker := by
      rw [← J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner]
      refine sup_le (iSup_le ?_) (iSup_le ?_)
      · intro i
        apply Submodule.span_le.mpr
        rintro _ rfl
        have hp := F.pair_peirceDifference a x (F.atom i)
        rw [hxEig a, F.peirceDifference_atom] at hp
        change J.traceBilinForm ((β a)^2 • x) (F.atom i) = B 0 at hp
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero] at hp
        exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ha))
      · intro ij y hy
        have hij := ij.property.ne
        let γ := differenceWeight ij.val.1 ij.val.2
        obtain ⟨b, hb⟩ : ∃ b, (β b)^2 ≠ (γ b)^2 := by
          by_contra! he
          rcases eq_or_eq_neg_of_forall_sq_eq β γ he with he | he
          · exact h _ _ hij he
          · exact h _ _ hij.symm (he.trans (differenceWeight_reverse _ _).symm)
        have hp := F.pair_peirceDifference b x y
        rw [hxEig b, F.peirceDifference_slot b hij hy] at hp
        change J.traceBilinForm ((β b)^2 • x) y = B ((γ b)^2 • y) at hp
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
        apply LinearMap.mem_ker.mpr
        change B y = 0
        by_contra hb'
        exact hb (mul_right_cancel₀ hb' hp)
    exact (J.traceForm_self_pos hx).ne' (LinearMap.mem_ker.mp (htop (Submodule.mem_top (x := x))))
  · rintro ⟨i, j, hij, rfl⟩
    obtain ⟨z, hz, hz0⟩ := (F.slot i j).ne_bot_iff.mp (F.slot_nonzero hJ hij)
    apply (F.restrictedWeightSpace _).ne_bot_iff.mpr
    refine ⟨F.raiseElement hz, F.range_raiseSlot_le_restrictedWeightSpace hij (F.raiseElement_mem_range hz), ?_⟩
    intro he
    have he0 := congrArg (fun Z : J.reducedStructureLie => Z.val (F.atom j)) he
    change F.raise i j z (F.atom j) = 0 at he0
    exact hz0 ((F.raise_source hij hz).symm.trans he0)

/-- A descending element `H_a` selects exactly the forward orientations as positive roots. -/
theorem restrictedWeightSpace_pos_iff (hJ : J.IsSimple) (a : SplitDiagonal n) (ha : StrictAnti a.val)
    (β : SplitDiagonal n →ₗ[ℝ] ℝ) :
    (F.restrictedWeightSpace β ≠ ⊥ ∧ 0 < β a) ↔
      ∃ i j : Fin n, i < j ∧ β = differenceWeight i j := by
  have hpos (i j : Fin n) : 0 < differenceWeight i j a ↔ i < j := by
    change 0 < a.val i - a.val j ↔ i < j
    exact sub_pos.trans ha.lt_iff_gt
  have hne {γ : SplitDiagonal n →ₗ[ℝ] ℝ} (hγ : 0 < γ a) : γ ≠ 0 := by
    rintro rfl
    exact (lt_irrefl (0 : ℝ)) hγ
  constructor
  · rintro ⟨hβ, hβpos⟩
    obtain ⟨i, j, _, rfl⟩ := (F.restrictedWeightSpace_ne_bot_iff_exists_differenceWeight hJ (hne hβpos)).mp hβ
    exact ⟨i, j, (hpos i j).mp hβpos, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    have hp := (hpos i j).mpr hij
    exact ⟨(F.restrictedWeightSpace_ne_bot_iff_exists_differenceWeight hJ (hne hp)).mpr
      ⟨i, j, hij.ne, rfl⟩, hp⟩

/-- A positive restricted root operator annihilates an atom of maximal diagonal coefficient. -/
theorem restrictedWeightSpace_apply_atom_eq_zero (a : SplitDiagonal n)
    {β : SplitDiagonal n →ₗ[ℝ] ℝ} (hβ : 0 < β a) {i : Fin n} (hi : ∀ j, a.val j ≤ a.val i)
    {Z : J.reducedStructureLie} (hZ : Z ∈ F.restrictedWeightSpace β) : Z.val (F.atom i) = 0 := by
  let x := Z.val (F.atom i)
  let c := a.val i + β a / 2
  have hc : a.val i < c := by dsimp [c]; linarith
  have hx : L (F.diagonal a.val) x = c • x := by
    have ha := congrArg (fun Z : J.reducedStructureLie => Z.val (F.atom i))
      ((F.mem_restrictedWeightSpace β).mp hZ a)
    change ⁅(2 : ℝ) • L (F.diagonal a.val), Z.val⁆ (F.atom i) = β a • x at ha
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.smul_apply, F.mul_diagonal_atom, smul_smul, map_smul] at ha
    change (2 : ℝ) • L (F.diagonal a.val) x - (2 * a.val i) • x = β a • x at ha
    unfold c
    linear_combination (norm := module) (1 / 2 : ℝ) • ha
  let B := J.traceBilinForm x
  have hpair (y : E) (b : ℝ) (hb : b ≤ a.val i) (hy : L (F.diagonal a.val) y = b • y) :
      y ∈ B.ker := by
    have he := J.traceAdjoint_pair (L (F.diagonal a.val)) x y
    rw [J.traceAdjoint_multiplication, hx, hy] at he
    change J.traceBilinForm (c • x) y = B (b • y) at he
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at he
    apply LinearMap.mem_ker.mpr
    by_contra h
    exact (ne_of_gt (hb.trans_lt hc)) (mul_right_cancel₀ h he)
  have htop : (⊤ : Submodule ℝ E) ≤ B.ker := by
    rw [← J.product.framePeirce_spanning F.atom F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner]
    refine sup_le (iSup_le ?_) (iSup_le ?_)
    · intro j
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact hpair (F.atom j) _ (hi j) (F.mul_diagonal_atom a.val j)
    · intro ij y hy
      refine hpair y _ ?_ (F.mul_diagonal_slot a.val ij.property.ne hy)
      linarith [hi ij.val.1, hi ij.val.2]
  by_contra h
  exact (J.traceForm_self_pos h).ne' (LinearMap.mem_ker.mp (htop (Submodule.mem_top (x := x))))

/-- The sum of the positive restricted root spaces kills every largest atom. -/
theorem positiveRestrictedWeightSpaceSum_apply_atom_eq_zero (a : SplitDiagonal n) {i : Fin n}
    (hi : ∀ j, a.val j ≤ a.val i) {Z : J.reducedStructureLie}
    (hZ : Z ∈ ⨆ β : {β : SplitDiagonal n →ₗ[ℝ] ℝ // 0 < β a}, F.restrictedWeightSpace β.val) :
    Z.val (F.atom i) = 0 := by
  let ev : J.reducedStructureLie →ₗ[ℝ] E :=
    { toFun := fun A => A.val (F.atom i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsum : (⨆ β : {β : SplitDiagonal n →ₗ[ℝ] ℝ // 0 < β a}, F.restrictedWeightSpace β.val) ≤ ev.ker :=
    iSup_le fun β _ h => LinearMap.mem_ker.mpr (F.restrictedWeightSpace_apply_atom_eq_zero a β.property hi h)
  exact LinearMap.mem_ker.mp (hsum hZ)

end Frame
end FiniteMemory.Jordan.EuclideanJordanData
