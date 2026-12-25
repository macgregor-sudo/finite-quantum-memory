module

public import FiniteMemory.Discussion.ComplexConeAmplitudeUniqueness

@[expose] public section

noncomputable section

open LieAlgebra Module TauCeti FiniteMemory.Jordan
open scoped Matrix.Norms.L2Operator TensorProduct BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

/-- Scalar extension preserves a real Lie equivalence with the usual tensor convention. -/
def complexifyLieEquiv {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing K] [LieAlgebra ℝ K]
    (e : L ≃ₗ⁅ℝ⁆ K) : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] K) := by
  let F := LinearEquiv.baseChange ℝ ℂ L K e.toLinearEquiv
  have h (z : ℂ) (X : L) : F (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] e X := rfl
  refine { F with map_lie' := fun {X Y} => ?_ }
  change F ⁅X,Y⁆ = ⁅F X,F Y⁆
  induction X using TensorProduct.inductionOn with
  | tmul z x =>
    induction Y using TensorProduct.inductionOn with
    | tmul w y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, h, h, h, LieAlgebra.ExtendScalars.bracket_tmul, e.map_lie]
    | add a b ha hb =>
      rw [lie_add (z ⊗ₜ[ℝ] x) a b, map_add, ha, hb, map_add, lie_add]
  | add a b ha hb => simp only [add_lie, map_add, ha, hb]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (C : HermitianMatrixCoordinates J.product ℂ n)

local notation "SL" => SpecialLinear.sl (Fin n) ℂ

/-- The complexified reduced structure Lie algebra of the complex Hermitian cone (the complexified
Lie algebra of its group `G`). -/
def complexConeLieComplexification (hJ : J.IsSimple) (hn : 0 < n) :
    (ℂ ⊗[ℝ] J.reducedStructureLie) ≃ₗ⁅ℂ⁆ (SL × SL) :=
  (complexifyLieEquiv (C.complexReducedLieEquiv hJ hn).symm).trans
    (complexifiedMatrixSlEquiv n)

theorem complexConeLieComplexification_tmul (hJ : J.IsSimple) (hn : 0 < n)
    (z : ℂ) (Z : J.reducedStructureLie) :
    let B := ((C.complexReducedLieEquiv hJ hn).symm Z : ComplexMatrix n)
    (C.complexConeLieComplexification hJ hn (z ⊗ₜ[ℝ] Z)).1.val = z • B ∧
      (C.complexConeLieComplexification hJ hn (z ⊗ₜ[ℝ] Z)).2.val =
        z • conjugateAmplitudeMatrix n B :=
  complexificationSplit_tmul z _

/-- Each real split direction maps to the same real diagonal in both complex summands. -/
theorem complexConeLieComplexification_diagonal (hJ : J.IsSimple) (hn : 0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) :
    let D : SL := ⟨Matrix.diagonal (fun i => (a i : ℂ)), diagonalTrace_zero a ha⟩
    C.complexConeLieComplexification hJ hn
      (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha) = (D,D) := by
  let B : complexTraceless n := ⟨Matrix.diagonal (fun i => (a i : ℂ)), diagonalTrace_zero a ha⟩
  have hB : (C.complexReducedLieEquiv hJ hn).symm (C.diagonalFrame.diagonalElement a ha) = B :=
    (C.complexReducedLieEquiv hJ hn).symm_apply_eq.mpr
      (C.complexTracelessToReduced_frameDiagonal hJ hn a ha).symm
  have hc : conjugateAmplitudeMatrix n B.val = B.val := by
    ext i j
    by_cases h : i = j <;> simp [B,h]
  obtain ⟨h₁,h₂⟩ := C.complexConeLieComplexification_tmul hJ hn 1 (C.diagonalFrame.diagonalElement a ha)
  change _ = ((⟨B.val, B.property⟩ : SL), (⟨B.val, B.property⟩ : SL))
  apply Prod.ext
  · apply Subtype.ext
    simpa only [hB, one_smul] using h₁
  · apply Subtype.ext
    simpa only [hB, one_smul, hc] using h₂

end

section NativeClassification

variable {r : ℕ}
local notation "I" => Fin (r + 2)
local notation "SL" => SpecialLinear.sl I ℂ
local notation "T" => specialLinearDiagonalCartan (r+1) ℂ

/-- The real traceless list representing the adjacent simple coroot. -/
def adjacentRealCoroot (i : Fin (r+1)) : I → ℝ :=
  Pi.single i.castSucc 1 - Pi.single i.succ 1

theorem adjacentRealCoroot_trace (i : Fin (r+1)) :
    ∑ j, adjacentRealCoroot i j = 0 := by
  unfold adjacentRealCoroot
  simp [Finset.sum_sub_distrib]

theorem adjacentRealCoroot_matrix (i : Fin (r+1)) :
    Matrix.diagonal (fun k => (adjacentRealCoroot i k : ℂ)) =
      ((specialLinearDiagonalCartanBasis (r+1) ℂ i).val : Matrix I I ℂ) := by
  rw [specialLinearDiagonalCartanBasis_apply, SpecialLinear.val_singleSubSingle]
  ext a b
  unfold adjacentRealCoroot
  by_cases h : a = b
  · subst b
    simp [Matrix.single, Pi.single_apply, eq_comm]
    split_ifs <;> norm_num
  · have he (k : I) : ¬ (k = a ∧ k = b) := fun hk => h (hk.1.symm.trans hk.2)
    simp [Matrix.single, h, he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} (C : HermitianMatrixCoordinates J.product ℂ (r+2))
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- In cone coordinates, the only irreducible modules with the specified half of the
top split weight are the standard and conjugate defining representations. -/
theorem complexCone_halfWeight_module_unique (hJ : J.IsSimple)
    (s : (ℂ ⊗[ℝ] J.reducedStructureLie) →ₗ⁅ℂ⁆ End ℂ V)
    (hir : ∀ W : Submodule ℂ V, (∀ Z, Set.MapsTo (s Z) W W) → W = ⊥ ∨ W = ⊤)
    (μ ν : Module.Dual ℂ T) (v : V) (hv : v ≠ 0)
    (hleft : ∀ D : T,
      s ((C.complexConeLieComplexification hJ (by omega)).symm (D.val,0)) v = μ D • v)
    (hright : ∀ D : T,
      s ((C.complexConeLieComplexification hJ (by omega)).symm (0,D.val)) v = ν D • v)
    (hupperLeft : ∀ (i j : I) (hij : i < j), s
      ((C.complexConeLieComplexification hJ (by omega)).symm
        (SpecialLinear.single i j hij.ne (1 : ℂ),0)) v = 0)
    (hupperRight : ∀ (i j : I) (hij : i < j), s
      ((C.complexConeLieComplexification hJ (by omega)).symm
        (0,SpecialLinear.single i j hij.ne (1 : ℂ))) v = 0)
    (hres : ∀ (a : I → ℝ) (ha : ∑ i, a i = 0),
      s (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha) v = (a 0 : ℂ) • v) :
    ∃ e : V ≃ₗ[ℂ] (I → ℂ),
      (∀ Z : J.reducedStructureLie, ∀ x : V,
        e (s (1 ⊗ₜ[ℝ] Z) x) = C.standardAmplitudeAction hJ (by omega) Z (e x)) ∨
      (∀ Z : J.reducedStructureLie, ∀ x : V,
        e (s (1 ⊗ₜ[ℝ] Z) x) = C.conjugateAmplitudeAction hJ (by omega) Z (e x)) := by
  let G := C.complexConeLieComplexification hJ (by omega)
  let R := s.comp G.symm.toLieHom
  have hRir (W : Submodule ℂ V) (hW : ∀ A, Set.MapsTo (R A) W W) :
      W = ⊥ ∨ W = ⊤ := by
    apply hir W
    intro Z
    have h := hW (G Z)
    change Set.MapsTo (s (G.symm (G Z))) W W at h
    rwa [G.symm_apply_apply] at h
  have hRres (i : Fin (r+1)) :
      let D := specialLinearDiagonalCartanBasis (r+1) ℂ i
      R (D.val,D.val) v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v := by
    let D := specialLinearDiagonalCartanBasis (r+1) ℂ i
    let a := adjacentRealCoroot i
    have ha : ∑ j, a j = 0 := adjacentRealCoroot_trace i
    have hD : G (1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha) = (D.val,D.val) := by
      have h := C.complexConeLieComplexification_diagonal hJ (by omega) a ha
      have e : (⟨Matrix.diagonal (fun k => (a k : ℂ)), diagonalTrace_zero a ha⟩ : SL) = D.val :=
        Subtype.ext (adjacentRealCoroot_matrix i)
      simpa only [e] using h
    have hDinv : G.symm (D.val,D.val) = 1 ⊗ₜ[ℝ] C.diagonalFrame.diagonalElement a ha :=
      G.symm_apply_eq.mpr hD.symm
    have htop : specialLinearEpsilon (r+1) ℂ (0 : I) D = (a 0 : ℂ) := by
      rw [specialLinearEpsilon_apply, ← adjacentRealCoroot_matrix i, Matrix.diagonal_apply_eq]
    change s (G.symm (D.val,D.val)) v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v
    rw [hDinv, htop]
    exact hres a ha
  obtain ⟨e,h⟩ := complexHalfWeight_module_unique R hRir μ ν v hv
    hleft hright hupperLeft hupperRight hRres
  have hR (Z : J.reducedStructureLie) (x : V) :
      R (G (1 ⊗ₜ[ℝ] Z)) x = s (1 ⊗ₜ[ℝ] Z) x := by
    change s (G.symm (G _)) x = _
    rw [G.symm_apply_apply]
  refine ⟨e, ?_⟩
  rcases h with hstd | hconj
  · left
    intro Z x
    have h := hstd (G (1 ⊗ₜ[ℝ] Z)) x
    have hB := (C.complexConeLieComplexification_tmul hJ (by omega) 1 Z).1
    let B := (C.complexReducedLieEquiv hJ (by omega)).symm Z
    have hA := C.standardAmplitude_on_traceless hJ (by omega) B
    change C.standardAmplitudeAction hJ (by omega) ((C.complexReducedLieEquiv hJ (by omega)) B) =
      B.val.toLin' at hA
    rw [LieEquiv.apply_symm_apply] at hA
    rw [hA]
    change (G (1 ⊗ₜ[ℝ] Z)).1.val = (1 : ℂ) • B.val at hB
    rw [hR, hB, one_smul] at h
    exact h
  · right
    intro Z x
    have h := hconj (G (1 ⊗ₜ[ℝ] Z)) x
    have hB := (C.complexConeLieComplexification_tmul hJ (by omega) 1 Z).2
    let B := (C.complexReducedLieEquiv hJ (by omega)).symm Z
    have hA := C.conjugateAmplitude_on_traceless hJ (by omega) B
    change C.conjugateAmplitudeAction hJ (by omega) ((C.complexReducedLieEquiv hJ (by omega)) B) =
      (conjugateAmplitudeMatrix (r+2) B.val).toLin' at hA
    rw [LieEquiv.apply_symm_apply] at hA
    rw [hA]
    change (G (1 ⊗ₜ[ℝ] Z)).2.val = (1 : ℂ) • conjugateAmplitudeMatrix (r+2) B.val at hB
    rw [hR, hB, one_smul] at h
    exact h

end NativeClassification

end FiniteMemory.HermitianMatrixCoordinates
