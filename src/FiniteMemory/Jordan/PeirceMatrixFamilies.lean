/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Capacity.MatrixFamilies
public import FiniteMemory.Jordan.Speciality

/-! Transport the surjective Peirce chart of the `albert-sequential-measurements` dependency
through the coefficient isomorphisms supplied by Hurwitz's theorem. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped BigOperators FiniteMemory Quaternion

namespace FiniteMemory.Jordan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : UnitalJordanProduct E} {hfr : P.FormallyReal} {n : ℕ} {c : Fin n → E}
  {r s t : Fin n} {C : P.PeirceTriangleCoordinates hfr c r s t}

local notation "A" => P.frameOffDiagonalSpace c r t
local notation "bar" => P.peirceCoefficientConjugate hfr c C

/-- The same coefficient change acts on every entry of the onto matrix chart. -/
private theorem coordinates_of_coefficient {K : Type*} [Ring K] [StarRing K]
    [Algebra ℝ K] [StarModule ℝ K] (H : P.PeirceHermitianMatrixEquivalence hfr c C)
    (f : A ≃ₗ[ℝ] K) (hunit : f C.unit = 1)
    (hmul : ∀ a b, f (C.product a b) = f a * f b)
    (hstar : ∀ a, f (bar a) = star (f a)) :
    Nonempty (HermitianMatrixCoordinates P K n) := by
  let T := f.toLinearMap.mapMatrix (m := Fin n) (n := Fin n)
  have ht (X : Matrix (Fin n) (Fin n) A) (i j : Fin n) : T X i j = f (X i j) := rfl
  have hherm (x : E) : IsSelfAdjoint (T (H.map x)) := by
    ext i j
    change star (f (H.map x j i)) = f (H.map x i j)
    rw [← hstar, ← H.hermitian x j i]
  let h := (T.comp H.map).codRestrict (selfAdjoint.submodule ℝ _) hherm
  have hi : Function.Injective h := by
    intro x y hxy
    apply H.injective
    funext i j
    apply f.injective
    exact congrArg (fun z : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) K) => z.val i j) hxy
  have ho : Function.Surjective h := by
    intro y
    let z : Matrix (Fin n) (Fin n) A := fun i j => f.symm (y.val i j)
    have hz : P.PeirceCoefficientHermitian hfr c C z := by
      intro i j
      apply f.injective
      rw [hstar]
      change f (f.symm _) = star (f (f.symm _))
      simp only [LinearEquiv.apply_symm_apply]
      exact (congrArg (fun m : Matrix (Fin n) (Fin n) K => m j i) y.property).symm
    obtain ⟨x,hx⟩ := H.onto z hz
    refine ⟨x, Subtype.ext ?_⟩
    ext i j
    change f (H.map x i j) = y.val i j
    rw [hx]
    exact f.apply_symm_apply _
  have hTmul (X Y : Matrix (Fin n) (Fin n) A) :
      T (P.peirceCoefficientMatrixMul hfr c C X Y) = T X * T Y := by
    ext i j
    rw [ht, P.peirceCoefficientMatrixMul_apply, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => hmul _ _
  refine ⟨⟨LinearEquiv.ofBijective h ⟨hi,ho⟩, ?_, ?_⟩⟩
  · ext i j
    change f (H.map P.unit i j) = _
    rw [H.unit]
    by_cases h : i = j
    · subst j
      simp [hunit]
    · simp [h]
  · intro x y
    change T (H.map (P.product x y)) = (1/2 : ℝ) • (T (H.map x) * T (H.map y) + _)
    rw [H.jordan, P.peirceCoefficientMatrixJordan_apply, map_smul, map_add, hTmul, hTmul]
    rfl

/-- The `albert-sequential-measurements` dependency keeps the Peirce product's ring instance
local to its Hurwitz proof.
Here the same unit and product feed the three named coefficient transports. -/
@[instance_reducible] private def coefficientRing
    (C : P.PeirceTriangleCoordinates hfr c r s t) : NonAssocRing A :=
  { (inferInstance : AddCommGroup A) with
    one := C.unit, mul := fun a b => C.product a b
    one_mul := C.unit_left, mul_one := C.unit_right
    left_distrib := fun a b d => (C.product a).map_add b d
    right_distrib := fun a b d => LinearMap.congr_fun (C.product.map_add a b) d
    zero_mul := fun a => LinearMap.congr_fun C.product.map_zero a
    mul_zero := fun a => (C.product a).map_zero }

/-- Retain the family names in the three associative branches of the pinned
composition-algebra classification. The fourth branch carries nonassociativity. -/
theorem matrixFamilies_or_nonassociative (H : P.PeirceHermitianMatrixEquivalence hfr c C) :
    Nonempty (HermitianMatrixCoordinates P ℝ n) ∨
    Nonempty (HermitianMatrixCoordinates P ℂ n) ∨
    Nonempty (HermitianMatrixCoordinates P ℍ[ℝ] n) ∨
    ¬ ∀ x y z, C.product (C.product x y) z = C.product x (C.product y z) := by
  let _ : NonAssocRing A := coefficientRing C
  let _ : IsScalarTower ℝ A A := ⟨fun q x y => LinearMap.congr_fun (C.product.map_smul q x) y⟩
  let _ : SMulCommClass ℝ A A := ⟨fun q x y => ((C.product x).map_smul q y).symm⟩
  let _ : CompositionAlgebra A :=
    ⟨P.frameOffDiagonalTraceForm hfr c r t, C.form_symmetric, C.form_positive, C.form_composition⟩
  let _ : Nontrivial A := nontrivial_of_ne C.unit 0 (P.peirceTriangle_unit_ne_zero hfr c C)
  have toStar {K : Type} [Ring K] [StarRing K] [Algebra ℝ K] [StarModule ℝ K]
      [CompositionAlgebra K] (f : A ≃ₗ[ℝ] K) (hf : CompositionAlgebra.IsCompIso f)
      (hK : ∀ x : K, CompositionAlgebra.cstar x = star x) :
      Nonempty (HermitianMatrixCoordinates P K n) := by
    let F : CompositionAlgebra.CompEmb A K := ⟨f.toLinearMap, hf.map_one, hf.map_mul, hf.map_nf⟩
    apply coordinates_of_coefficient H f hf.map_one hf.map_mul
    intro a
    rw [show bar a = CompositionAlgebra.cstar a from P.peirceCoefficientConjugate_apply hfr c C a]
    exact (F.map_cstar a).trans (hK _)
  rcases CompositionAlgebra.hurwitz_classification (C := A) with ⟨f,hf⟩ | ⟨f,hf⟩ | ⟨f,hf⟩ | ⟨f,hf⟩
  · exact Or.inl (toStar f hf fun x => by simp)
  · exact Or.inr (Or.inl (toStar f hf fun x => by rw [Complex.cstar_eq]; rfl))
  · exact Or.inr (Or.inr (Or.inl (toStar f hf fun x => by
      apply Quaternion.ext <;> simp [Quaternion.cstar_eq])))
  · right; right; right
    intro ha
    obtain ⟨a,b,d,h⟩ := _root_.Octonion.non_associative
    have he := congrArg f (ha (f.symm a) (f.symm b) (f.symm d))
    change f ((f.symm a * f.symm b) * f.symm d) = f (f.symm a * (f.symm b * f.symm d)) at he
    apply h
    change (a * b) * d = a * (b * d)
    simpa only [hf.map_mul, LinearEquiv.apply_symm_apply] using he

namespace EuclideanJordanData

/-- A simple algebra of rank at least three is an entire Hermitian matrix
family over a named coefficient algebra. The exceptional branch has rank three. -/
theorem matrixFamilies_of_frame {J : EuclideanJordanData E} (F : J.Frame n)
    (hn : 3 ≤ n) (hJ : J.IsSimple) :
    Nonempty (HermitianMatrixCoordinates J.product ℝ n) ∨
    Nonempty (HermitianMatrixCoordinates J.product ℂ n) ∨
    Nonempty (HermitianMatrixCoordinates J.product ℍ[ℝ] n) ∨ n = 3 ∧ J.IsAlbert := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i < j := by change 0 < 1; decide
  have hjk : j < k := by change 1 < 2; decide
  have first (a : Fin n) (hi : a ≠ i) (hj : a ≠ j) (hk : a ≠ k) : k < a := by
    have h0 : a.val ≠ 0 := fun h => hi (Fin.ext h)
    have h1 : a.val ≠ 1 := fun h => hj (Fin.ext h)
    have h2 : a.val ≠ 2 := fun h => hk (Fin.ext h)
    change 2 < a.val
    omega
  obtain ⟨C,⟨H⟩⟩ := J.product.exists_peirceHermitianMatrixEquivalence_of_simple F.atom
    F.isAtom F.orthogonal F.sum_eq_unit J.associative_inner hJ hij hjk first
  rcases matrixFamilies_or_nonassociative H with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  have he : n = 3 := by
    by_contra hn'
    let l : Fin n := ⟨3, by omega⟩
    have hkl : k < l := by change 2 < 3; decide
    obtain ⟨v,hv⟩ := J.product.exists_frameOffDiagonal_traceUnit J.formallyReal F.atom
      (J.product.frameOffDiagonal_ne_bot_of_simple F.atom F.isAtom F.orthogonal F.sum_eq_unit
        J.associative_inner hJ k l hkl.ne)
    exact h (J.product.peirceTriangle_product_associative_of_four J.formallyReal F.atom C
      F.isAtom F.orthogonal F.sum_eq_unit hij.ne (hij.trans hjk).ne ((hij.trans hjk).trans hkl).ne
      hjk.ne (hjk.trans hkl).ne hkl.ne v hv)
  subst n
  obtain ⟨f⟩ := (J.product.peirceCoefficient_associative_or_nativeOctonion J.formallyReal F.atom C).resolve_left h
  obtain ⟨e⟩ := J.product.exists_nativeAlbertJordanIso_of_coefficients J.formallyReal F.atom C f H
  exact ⟨rfl, e.map, e.unit, e.product⟩

theorem matrixFamilies_of_rank_ge_three (J : EuclideanJordanData E) (hJ : J.IsSimple)
    (hr : 3 ≤ J.rank) :
    Nonempty (HermitianMatrixCoordinates J.product ℝ J.rank) ∨
    Nonempty (HermitianMatrixCoordinates J.product ℂ J.rank) ∨
    Nonempty (HermitianMatrixCoordinates J.product ℍ[ℝ] J.rank) ∨ J.rank = 3 ∧ J.IsAlbert :=
  matrixFamilies_of_frame (Classical.choice (Classical.choose_spec J.exists_frame)) hr hJ

end EuclideanJordanData
end FiniteMemory.Jordan
