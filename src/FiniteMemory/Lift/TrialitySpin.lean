module

public import FiniteMemory.Lift.CompactCoordinates
public import WindowProbabilityChart
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Factorization
import Mathlib.Data.List.Induction
public import Mathlib.Algebra.Group.MinimalAxioms

/-! The Clifford spin representation on two octonion summands. -/

public section
noncomputable section

namespace FiniteMemory.Lift

open CliffordAlgebra Glennie TauCeti
open AlbertSequential.WindowProbability (octonionChartCoordinates octNormSq_octonionChartCoordinates)

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- The squared norm on the pinned octonions as a positive quadratic form. -/
@[expose] def octonionCliffordForm : QuadraticForm ℝ Glennie.Octonion :=
  (realCliffordForm 8 0).comp octonionChartCoordinates.symm.toLinearMap

@[simp] theorem octonionCliffordForm_apply (x : Glennie.Octonion) :
    octonionCliffordForm x = Glennie.octNormSq x := by
  calc
    octonionCliffordForm x = ∑ i : Fin 8, (octonionChartCoordinates.symm x i)^2 := by
      change realCliffordForm 8 0 (octonionChartCoordinates.symm x) = _
      rw [realCliffordForm_zero_eq_weightedSumSquares_one, QuadraticMap.weightedSumSquares_apply]
      simp [pow_two]
    _ = AlbertSequential.octNormSq (octonionChartCoordinates (octonionChartCoordinates.symm x)) :=
      (octNormSq_octonionChartCoordinates _).symm
    _ = Glennie.octNormSq x := by
      exact (congrArg AlbertSequential.octNormSq
        (octonionChartCoordinates.apply_symm_apply x)).trans (PlaneTriality.normSq_transport x)

theorem octonionCliffordForm_posDef : octonionCliffordForm.PosDef := by
  intro x hx
  rw [octonionCliffordForm_apply]
  exact lt_of_le_of_ne (octNormSq_nonneg x)
    (fun hz => hx ((octNormSq_eq_zero x).mp hz.symm))

/-- The pinned real octonion coordinates identify the quadratic space with the compact form. -/
@[expose] def octonionCliffordCoordinates :
    (realCliffordForm 8 0).IsometryEquiv octonionCliffordForm where
  toLinearEquiv := octonionChartCoordinates
  map_app' x := by
    change realCliffordForm 8 0 (octonionChartCoordinates.symm (octonionChartCoordinates x)) = _
    rw [LinearEquiv.symm_apply_apply]

abbrev NativeSpinEight := spinGroup octonionCliffordForm

abbrev NativeOctonionSpinors := Glennie.Octonion × Glennie.Octonion

private def octGamma : Glennie.Octonion →ₗ[ℝ] Module.End ℝ NativeOctonionSpinors where
  toFun x :=
    { toFun := fun uv => (octMul x uv.2, octMul (octConj x) uv.1)
      map_add' := fun u v => Prod.ext (octMul_add_right _ _ _) (octMul_add_right _ _ _)
      map_smul' := fun r u => Prod.ext (octMul_smul_right _ _ _) (octMul_smul_right _ _ _) }
  map_add' x y := by
    apply LinearMap.ext
    intro uv
    refine Prod.ext (octMul_add_left _ _ _) ?_
    change octMul (octConj (x+y)) uv.1 = octMul (octConj x) uv.1 + octMul (octConj y) uv.1
    rw [octConj_add, octMul_add_left]
  map_smul' r x := by
    apply LinearMap.ext
    intro uv
    refine Prod.ext (octMul_smul_left _ _ _) ?_
    change octMul (octConj (r • x)) uv.1 = r • octMul (octConj x) uv.1
    rw [octConj_smul, octMul_smul_left]

private theorem octGamma_sq (x : Glennie.Octonion) :
    octGamma x * octGamma x = algebraMap ℝ (Module.End ℝ NativeOctonionSpinors) (octonionCliffordForm x) := by
  apply LinearMap.ext
  intro uv
  rw [Algebra.algebraMap_eq_smul_one, octonionCliffordForm_apply]
  exact Prod.ext (octMul_left_conj_cancel _ _) (octMul_conj_left_cancel _ _)

/-- The real Clifford representation with its two half-spin spaces. -/
def nativeSpinorRep : CliffordAlgebra octonionCliffordForm →ₐ[ℝ] Module.End ℝ NativeOctonionSpinors :=
  CliffordAlgebra.lift octonionCliffordForm ⟨octGamma, octGamma_sq⟩

private theorem rep_ι (x : Glennie.Octonion) (u v : Glennie.Octonion) :
    nativeSpinorRep (ι octonionCliffordForm x) (u, v) =
      (octMul x v, octMul (octConj x) u) := by
  rw [nativeSpinorRep, CliffordAlgebra.lift_ι_apply]
  rfl

private theorem unitword_blocks (l : List Glennie.Octonion)
    (hunit : ∀ v ∈ l, octNormSq v = 1) (hlen : Even l.length) :
    ∃ c b : Module.End ℝ Glennie.Octonion,
      (∀ u v, nativeSpinorRep (l.map (ι octonionCliffordForm)).prod (u,v) = (c u,b v)) ∧
      (∀ u, octNormSq (c u) = octNormSq u) ∧ (∀ v, octNormSq (b v) = octNormSq v) := by
  induction l using List.twoStepInduction with
  | nil =>
    exact ⟨1, 1, fun u v => by simp, fun _ => rfl, fun _ => rfl⟩
  | singleton x => simp at hlen
  | cons_cons x y l ih =>
    have hx := hunit x (by simp)
    have hy := hunit y (by simp)
    have ht : Even l.length := by simpa [List.length_cons, Nat.even_add_one] using hlen
    obtain ⟨c, b, hab, hc, hb⟩ := ih (fun z hz => hunit z (by simp [hz])) ht
    refine ⟨{ toFun := fun v => octMul x (octMul (octConj y) (c v))
              map_add' := ?_
              map_smul' := ?_ },
            { toFun := fun v => octMul (octConj x) (octMul y (b v))
              map_add' := ?_
              map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro u v
      simp only [map_add, octMul_add_right]
    · intro r u
      simp only [map_smul, octMul_smul_right, RingHom.id_apply]
    · intro u v
      simp only [map_add, octMul_add_right]
    · intro r u
      simp only [map_smul, octMul_smul_right, RingHom.id_apply]
    · intro u v
      simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, hab, rep_ι]
      rfl
    · intro u
      change octNormSq (octMul x (octMul (octConj y) (c u))) = _
      rw [octNormSq_mul, octNormSq_mul, octNormSq_conj, hx, hy, hc, one_mul, one_mul]
    · intro v
      change octNormSq (octMul (octConj x) (octMul y (b v))) = _
      rw [octNormSq_mul, octNormSq_mul, octNormSq_conj, hx, hy, hb, one_mul, one_mul]

private theorem nativeSpin_blocks (s : NativeSpinEight) :
    ∃ c b : Module.End ℝ Glennie.Octonion,
      (∀ u v, nativeSpinorRep (s : CliffordAlgebra octonionCliffordForm) (u,v) = (c u,b v)) ∧
      (∀ u, octNormSq (c u) = octNormSq u) ∧ (∀ v, octNormSq (b v) = octNormSq v) := by
  obtain ⟨l, hu, hl, _, hs⟩ := exists_normalized_list_of_spinGroup s
  rw [hs]
  apply unitword_blocks l _ hl
  intro x hx
  rcases hu x hx with hp | hn
  · exact (octonionCliffordForm_apply _).symm.trans hp
  · rw [octonionCliffordForm_apply] at hn
    have h := octNormSq_nonneg x
    linarith

private def spinorCLin (s : NativeSpinEight) : Module.End ℝ Glennie.Octonion :=
  (LinearMap.fst ℝ Glennie.Octonion Glennie.Octonion).comp
    ((nativeSpinorRep (s : CliffordAlgebra octonionCliffordForm)).comp (LinearMap.inl ℝ _ _))

private def spinorBLin (s : NativeSpinEight) : Module.End ℝ Glennie.Octonion :=
  (LinearMap.snd ℝ Glennie.Octonion Glennie.Octonion).comp
    ((nativeSpinorRep (s : CliffordAlgebra octonionCliffordForm)).comp (LinearMap.inr ℝ _ _))

private theorem rep_blocks (s : NativeSpinEight) (u v : Glennie.Octonion) :
    nativeSpinorRep (s : CliffordAlgebra octonionCliffordForm) (u,v) =
      (spinorCLin s u, spinorBLin s v) := by
  obtain ⟨c, b, h, _, _⟩ := nativeSpin_blocks s
  exact (h u v).trans (Prod.ext (congrArg Prod.fst (h u 0)).symm
    (congrArg Prod.snd (h 0 v)).symm)

private theorem spinorCLin_norm (s : NativeSpinEight) (u : Glennie.Octonion) :
    octNormSq (spinorCLin s u) = octNormSq u := by
  obtain ⟨c, b, h, hc, _⟩ := nativeSpin_blocks s
  exact (congrArg (octNormSq ∘ Prod.fst) (h u 0)).trans (hc u)

private theorem spinorBLin_norm (s : NativeSpinEight) (v : Glennie.Octonion) :
    octNormSq (spinorBLin s v) = octNormSq v := by
  obtain ⟨c, b, h, _, hb⟩ := nativeSpin_blocks s
  exact (congrArg (octNormSq ∘ Prod.snd) (h 0 v)).trans (hb v)

private theorem rep_mul_apply (s t : NativeSpinEight) (uv : NativeOctonionSpinors) :
    nativeSpinorRep ((s * t : NativeSpinEight) : CliffordAlgebra octonionCliffordForm) uv =
      nativeSpinorRep (s : CliffordAlgebra octonionCliffordForm)
        (nativeSpinorRep (t : CliffordAlgebra octonionCliffordForm) uv) := by
  change nativeSpinorRep ((s : CliffordAlgebra octonionCliffordForm) *
    (t : CliffordAlgebra octonionCliffordForm)) uv = _
  rw [map_mul, mul_apply_eq_comp]

private theorem spinorCLin_mul (s t : NativeSpinEight) (u : Glennie.Octonion) :
    spinorCLin (s * t) u = spinorCLin s (spinorCLin t u) := by
  have h := rep_mul_apply s t (u, 0)
  rw [rep_blocks, rep_blocks t, rep_blocks s] at h
  have hfst := congrArg Prod.fst h
  exact hfst

private theorem spinorBLin_mul (s t : NativeSpinEight) (v : Glennie.Octonion) :
    spinorBLin (s * t) v = spinorBLin s (spinorBLin t v) := by
  have h := rep_mul_apply s t (0, v)
  rw [rep_blocks, rep_blocks t, rep_blocks s] at h
  have hsnd := congrArg Prod.snd h
  exact hsnd

@[local simp] private theorem spinorCLin_one (u : Glennie.Octonion) :
    spinorCLin 1 u = u := by
  change (nativeSpinorRep 1 (u,0)).1 = u
  simp

@[local simp] private theorem spinorBLin_one (v : Glennie.Octonion) :
    spinorBLin 1 v = v := by
  change (nativeSpinorRep 1 (0,v)).2 = v
  simp

def spinorC (s : NativeSpinEight) : Glennie.Octonion ≃ₗ[ℝ] Glennie.Octonion :=
  LinearEquiv.ofLinearMap (spinorCLin s) (spinorCLin s⁻¹)
    (by apply LinearMap.ext; intro u; change spinorCLin s (spinorCLin s⁻¹ u) = u; rw [← spinorCLin_mul]; simp)
    (by apply LinearMap.ext; intro u; change spinorCLin s⁻¹ (spinorCLin s u) = u; rw [← spinorCLin_mul]; simp)

def spinorB (s : NativeSpinEight) : Glennie.Octonion ≃ₗ[ℝ] Glennie.Octonion :=
  LinearEquiv.ofLinearMap (spinorBLin s) (spinorBLin s⁻¹)
    (by apply LinearMap.ext; intro u; change spinorBLin s (spinorBLin s⁻¹ u) = u; rw [← spinorBLin_mul]; simp)
    (by apply LinearMap.ext; intro u; change spinorBLin s⁻¹ (spinorBLin s u) = u; rw [← spinorBLin_mul]; simp)

/-- The vector and the two half-spin actions give the related triple. -/
@[expose] def nativeSpinTriality (s : NativeSpinEight) : Glennie.OctRelatedTriple where
  A := spinVectorAction octonionCliffordForm s
  B := spinorB s
  C := spinorC s
  norm_A x := by
    simpa only [octonionCliffordForm_apply] using spinVectorAction_map_app octonionCliffordForm s x
  norm_B := by exact spinorBLin_norm s
  norm_C := by exact spinorCLin_norm s
  product x y := by
    have h := congrArg
      (fun z : CliffordAlgebra octonionCliffordForm => nativeSpinorRep z (0,y))
      (ι_spinVectorAction_apply_mul octonionCliffordForm s x)
    simp only [map_mul, mul_apply_eq_comp] at h
    rw [rep_blocks s, rep_ι, rep_ι, rep_blocks s] at h
    have hfst := congrArg Prod.fst h
    exact hfst

namespace NativeTriality

theorem ext (g h : OctRelatedTriple)
    (hA : g.A = h.A) (hB : g.B = h.B) (hC : g.C = h.C) : g = h := by
  cases g
  cases h
  simp_all

instance : Mul OctRelatedTriple := ⟨OctRelatedTriple.comp⟩

instance : One OctRelatedTriple where
  one :=
    { A := LinearEquiv.refl ℝ _
      B := LinearEquiv.refl ℝ _
      C := LinearEquiv.refl ℝ _
      norm_A := fun _ => rfl
      norm_B := fun _ => rfl
      norm_C := fun _ => rfl
      product := fun _ _ => rfl }

instance : Inv OctRelatedTriple where
  inv g :=
    { A := g.A.symm
      B := g.B.symm
      C := g.C.symm
      norm_A := fun x => by simpa only [LinearEquiv.apply_symm_apply] using (g.norm_A (g.A.symm x)).symm
      norm_B := fun x => by simpa only [LinearEquiv.apply_symm_apply] using (g.norm_B (g.B.symm x)).symm
      norm_C := fun x => by simpa only [LinearEquiv.apply_symm_apply] using (g.norm_C (g.C.symm x)).symm
      product := fun x y => by
        apply g.C.injective
        rw [g.C.apply_symm_apply, ← g.product, g.A.apply_symm_apply, g.B.apply_symm_apply] }

instance : Group OctRelatedTriple :=
  Group.ofLeftAxioms
    (fun g h k => ext _ _ (by rfl) (by rfl) (by rfl))
    (fun g => ext _ _ (by rfl) (by rfl) (by rfl))
    (fun g => ext _ _ (LinearEquiv.ext g.A.symm_apply_apply)
      (LinearEquiv.ext g.B.symm_apply_apply) (LinearEquiv.ext g.C.symm_apply_apply))

@[simp] theorem mul_A (g h : OctRelatedTriple) (x : Glennie.Octonion) :
    (g * h).A x = g.A (h.A x) := rfl

@[simp] theorem mul_B (g h : OctRelatedTriple) (x : Glennie.Octonion) :
    (g * h).B x = g.B (h.B x) := rfl

@[simp] theorem mul_C (g h : OctRelatedTriple) (x : Glennie.Octonion) :
    (g * h).C x = g.C (h.C x) := rfl

@[simp] theorem one_A (x : Glennie.Octonion) : (1 : OctRelatedTriple).A x = x := rfl
@[simp] theorem one_B (x : Glennie.Octonion) : (1 : OctRelatedTriple).B x = x := rfl
@[simp] theorem one_C (x : Glennie.Octonion) : (1 : OctRelatedTriple).C x = x := rfl

@[simp] theorem inv_A (g : OctRelatedTriple) (x : Glennie.Octonion) :
    g⁻¹.A x = g.A.symm x := rfl

end NativeTriality

/-- Spin triality on all three components respects composition in the group. -/
@[expose] def nativeSpinTrialityHom : NativeSpinEight →* OctRelatedTriple where
  toFun := nativeSpinTriality
  map_one' := by
    apply NativeTriality.ext
    · exact spinVectorAction_one octonionCliffordForm
    · exact LinearEquiv.ext spinorBLin_one
    · exact LinearEquiv.ext spinorCLin_one
  map_mul' s t := by
    apply NativeTriality.ext
    · exact spinVectorAction_mul octonionCliffordForm s t
    · exact LinearEquiv.ext (spinorBLin_mul s t)
    · exact LinearEquiv.ext (spinorCLin_mul s t)

@[simp] theorem nativeSpinTrialityHom_A (s : NativeSpinEight) :
    (nativeSpinTrialityHom s).A = spinVectorAction octonionCliffordForm s := rfl

private def nativeSpinNegOne : NativeSpinEight :=
  spinGroup.negOne octonionCliffordForm octonionCliffordForm_posDef.anisotropic.nondegenerate.ne_zero

@[local simp] private theorem nativeSpinNegOne_B (x : Glennie.Octonion) :
    (nativeSpinTrialityHom nativeSpinNegOne).B x = -x := by
  change (nativeSpinorRep (nativeSpinNegOne : CliffordAlgebra octonionCliffordForm) (0,x)).2 = _
  simp [nativeSpinNegOne, spinGroup.coe_negOne]

@[local simp] private theorem nativeSpinNegOne_C (x : Glennie.Octonion) :
    (nativeSpinTrialityHom nativeSpinNegOne).C x = -x := by
  change (nativeSpinorRep (nativeSpinNegOne : CliffordAlgebra octonionCliffordForm) (x,0)).1 = _
  simp [nativeSpinNegOne, spinGroup.coe_negOne]

private theorem nativeSpinNegOne_A (x : Glennie.Octonion) :
    (nativeSpinTrialityHom nativeSpinNegOne).A x = x := by
  have h := (mem_ker_spinToSpecialOrthogonal_iff _ octonionCliffordForm_posDef.anisotropic.nondegenerate
    nativeSpinNegOne).mpr (Or.inr rfl)
  change spinToSpecialOrthogonal octonionCliffordForm nativeSpinNegOne = 1 at h
  rw [nativeSpinTrialityHom_A, ← coe_spinToSpecialOrthogonal_apply, h]
  rfl

theorem nativeSpinTrialityHom_injective : Function.Injective nativeSpinTrialityHom := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Subgroup.eq_bot_iff_forall]
  intro s hs'
  have hs := MonoidHom.mem_ker.mp hs'
  have hA : spinToSpecialOrthogonal octonionCliffordForm s = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    rw [coe_spinToSpecialOrthogonal_apply, ← nativeSpinTrialityHom_A, hs]
    rfl
  have h := (mem_ker_spinToSpecialOrthogonal_iff _ octonionCliffordForm_posDef.anisotropic.nondegenerate
    s).mp hA
  rcases h with rfl | hs'
  · rfl
  · change s = nativeSpinNegOne at hs'
    subst s
    have hB := congrArg (fun g : OctRelatedTriple => (g.B (octScalar 1)).1.re) hs
    simp [octScalar] at hB
    linarith

/-- The right nucleus of the division octonions consists of real scalars.
The coordinate test uses the same three pairs as the pinned Albert derivation proof. -/
private theorem native_right_nucleus (z : Glennie.Octonion)
    (h : ∀ x y, octMul (octMul x y) z = octMul x (octMul y z)) :
    z = octScalar z.1.re := by
  let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let l : Quaternion ℝ := 1
  have h0 := h (i,0) (j,0)
  have h1 := h (i,0) (0,l)
  have h2 := h (j,0) (0,l)
  have c0 := congrArg (fun x : Glennie.Octonion => x.2.re) h0
  have c1 := congrArg (fun x : Glennie.Octonion => x.2.imI) h0
  have c2 := congrArg (fun x : Glennie.Octonion => x.2.imJ) h0
  have c3 := congrArg (fun x : Glennie.Octonion => x.2.imK) h0
  have c4 := congrArg (fun x : Glennie.Octonion => x.2.imJ) h1
  have c5 := congrArg (fun x : Glennie.Octonion => x.2.imK) h1
  have c6 := congrArg (fun x : Glennie.Octonion => x.2.imK) h2
  simp [i,j,l,octMul] at c0 c1 c2 c3 c4 c5 c6
  apply Prod.ext
  · apply Quaternion.ext
    · rfl
    all_goals (change _ = (0 : ℝ); linarith)
  · apply Quaternion.ext <;> change _ = (0 : ℝ) <;> linarith

private theorem native_triality_identity_A (g : OctRelatedTriple)
    (hA : ∀ x, g.A x = x) :
    g = 1 ∨ g = nativeSpinTrialityHom nativeSpinNegOne := by
  have hBC (y : Glennie.Octonion) : g.B y = g.C y := by
    simpa only [hA, octMul_scalar_left, one_smul] using g.product (octScalar 1) y
  let z := g.B (octScalar 1)
  have hform (x : Glennie.Octonion) : g.B x = octMul x z := by
    rw [hBC x]
    simpa only [hA, octMul_scalar_right, one_smul] using (g.product x (octScalar 1)).symm
  have hz : z = octScalar z.1.re := native_right_nucleus z (by
    intro x y
    rw [← hform, hBC, ← g.product, hA, hform])
  have hnorm : z.1.re ^ 2 = 1 := by
    have h := g.norm_B (octScalar 1)
    change octNormSq z = _ at h
    rw [hz] at h
    simpa [octNormSq, octScalar, Quaternion.normSq_def', pow_two] using h
  have hs : z.1.re = 1 ∨ z.1.re = -1 := by
    exact sq_eq_one_iff.mp hnorm
  rcases hs with hs | hs
  · left
    apply NativeTriality.ext _ _ (LinearEquiv.ext hA)
    · apply LinearEquiv.ext
      intro x
      rw [hform, hz, hs, octMul_scalar_right, one_smul, NativeTriality.one_B]
    · apply LinearEquiv.ext
      intro x
      rw [← hBC, hform, hz, hs, octMul_scalar_right, one_smul, NativeTriality.one_C]
  · right
    apply NativeTriality.ext _ _ (LinearEquiv.ext fun x => (hA x).trans (nativeSpinNegOne_A x).symm)
    · apply LinearEquiv.ext
      intro x
      rw [hform, hz, hs, octMul_scalar_right, neg_one_smul, nativeSpinNegOne_B]
    · apply LinearEquiv.ext
      intro x
      rw [← hBC, hform, hz, hs, octMul_scalar_right, neg_one_smul, nativeSpinNegOne_C]

/-- An orientation-preserving related triple is in the image of real Spin(8). -/
theorem nativeSpinTrialityHom_lifts_of_det (g : OctRelatedTriple)
    (hdet : LinearEquiv.det g.A = 1) : ∃ s, nativeSpinTrialityHom s = g := by
  let a : QuadraticMap.specialOrthogonalGroup octonionCliffordForm :=
    ⟨g.A, QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
      ⟨QuadraticMap.mem_orthogonalGroup_iff.mpr (by
        intro x
        simpa only [octonionCliffordForm_apply] using g.norm_A x), hdet⟩⟩
  obtain ⟨s, hs⟩ := spinToSpecialOrthogonal_surjective_of_posDef _ octonionCliffordForm_posDef a
  have hA : (nativeSpinTrialityHom s).A = g.A := by
    apply LinearEquiv.ext
    intro x
    rw [nativeSpinTrialityHom_A, ← coe_spinToSpecialOrthogonal_apply, hs]
  rcases native_triality_identity_A (g * (nativeSpinTrialityHom s)⁻¹) (by
      intro x
      rw [NativeTriality.mul_A, NativeTriality.inv_A, hA, LinearEquiv.apply_symm_apply]) with ht | ht
  · exact ⟨s, by simpa using congrArg (· * nativeSpinTrialityHom s) ht.symm⟩
  · refine ⟨nativeSpinNegOne * s, ?_⟩
    rw [map_mul, ← ht, inv_mul_cancel_right]

private theorem native_conj_det : LinearEquiv.det octConjEquiv = (-1 : ℝˣ) := by
  let d : Fin 8 → ℝ := ![1,-1,-1,-1,-1,-1,-1,-1]
  let e := octonionChartCoordinates.symm
  have h : ((e.symm.trans octConjEquiv).trans e).toLinearMap = Matrix.toLin' (Matrix.diagonal d) := by
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_apply]
    funext i
    rw [Matrix.mulVec_diagonal]
    change octonionChartCoordinates.symm (octConj (octonionChartCoordinates x)) i = d i * x i
    fin_cases i <;> simp [d, octonionChartCoordinates, octConj] <;> rfl
  apply Units.ext
  simp only [LinearEquiv.coe_det, Units.val_neg, Units.val_one]
  rw [← LinearMap.det_conj octConjEquiv.toLinearMap e]
  change LinearMap.det ((e.symm.trans octConjEquiv).trans e).toLinearMap = _
  rw [h, ← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin', Matrix.det_diagonal]
  norm_num [d, Fin.prod_univ_succ]

/-- The first component of an octonionic related triple cannot be octonion conjugation. -/
private theorem no_native_triality_conj (g : OctRelatedTriple) : g.A ≠ octConjEquiv := by
  intro hA
  have hA' (x : Glennie.Octonion) : g.A x = octConj x := by
    rw [hA]
    rfl
  have hBC (y : Glennie.Octonion) : g.B y = g.C y := by
    simpa only [hA', octConj_scalar, octMul_scalar_left, one_smul]
      using g.product (octScalar 1) y
  let p := g.B (octScalar 1)
  have hform (x : Glennie.Octonion) : g.B x = octMul (octConj x) p := by
    rw [hBC x]
    simpa only [hA', octMul_scalar_right, one_smul] using (g.product x (octScalar 1)).symm
  have h (x y : Glennie.Octonion) : octMul (octConj x) (octMul (octConj y) p) =
      octMul (octConj (octMul x y)) p := by
    rw [← hA', ← hform, g.product, ← hBC, hform]
  let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := QuaternionAlgebra.ext_iff.mp (congrArg Prod.fst (h (i, 0) (j, 0)))
  obtain ⟨h₅, h₆, -, -⟩ := QuaternionAlgebra.ext_iff.mp (congrArg Prod.snd (h (0, 1) (0, i)))
  obtain ⟨-, -, h₇, h₈⟩ := QuaternionAlgebra.ext_iff.mp (congrArg Prod.snd (h (0, j) (0, k)))
  simp [octMul, octConj, i, j, k] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have hp : p = 0 := by
    apply Prod.ext
    · apply Quaternion.ext <;> simp <;> linarith
    · apply Quaternion.ext <;> simp <;> linarith
  have hzero := g.B.injective (hp.trans (map_zero g.B).symm)
  have hr := congrArg (fun x : Glennie.Octonion => x.1.re) hzero
  norm_num [octScalar] at hr

/-- Every multiplication-related triple is proper on its vector component. -/
theorem nativeTriality_det_A (g : OctRelatedTriple) : LinearEquiv.det g.A = 1 := by
  let Q := octonionCliffordForm
  let a : QuadraticMap.orthogonalGroup Q :=
    ⟨g.A, QuadraticMap.mem_orthogonalGroup_iff.mpr (by
      intro x
      simpa only [Q, octonionCliffordForm_apply] using g.norm_A x)⟩
  have hn := octonionCliffordForm_posDef.anisotropic.nondegenerate
  have hsep : Q.polarBilin.SeparatingLeft := by
    rw [LinearMap.separatingLeft_iff_ker_eq_bot, ← QuadraticMap.radical_eq_ker_polarBilin]
    exact hn.radical_eq_bot
  have hs := QuadraticMap.orthogonalDet_sq hsep a
  rw [QuadraticMap.orthogonalDet_apply] at hs
  change LinearEquiv.det g.A ^ 2 = 1 at hs
  have hs' : ((LinearEquiv.det g.A : ℝˣ) : ℝ)^2 = 1 := by
    simpa using congrArg (fun u : ℝˣ => (u : ℝ)) hs
  rcases sq_eq_one_iff.mp hs' with h | h
  · exact Units.ext h
  · exfalso
    have hg : LinearEquiv.det g.A = (-1 : ℝˣ) := Units.ext h
    let f := g.A.symm.trans octConjEquiv
    have hf (x : Glennie.Octonion) : Q (f x) = Q x := by
      change Q (octConj (g.A.symm x)) = Q x
      simp only [Q, octonionCliffordForm_apply, octNormSq_conj]
      simpa only [LinearEquiv.apply_symm_apply] using (g.norm_A (g.A.symm x)).symm
    have hfd : LinearEquiv.det f = 1 := by
      dsimp [f]
      rw [LinearEquiv.det_trans, show g.A.symm = g.A⁻¹ from rfl, map_inv, hg, native_conj_det]
      simp
    let F : QuadraticMap.specialOrthogonalGroup Q :=
      ⟨f, QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
        ⟨QuadraticMap.mem_orthogonalGroup_iff.mpr hf, hfd⟩⟩
    obtain ⟨s, hs⟩ := spinToSpecialOrthogonal_surjective_of_posDef _ octonionCliffordForm_posDef F
    apply no_native_triality_conj (nativeSpinTrialityHom s * g)
    apply LinearEquiv.ext
    intro x
    rw [NativeTriality.mul_A, nativeSpinTrialityHom_A, ← coe_spinToSpecialOrthogonal_apply, hs]
    change octConj (g.A.symm (g.A x)) = octConj x
    rw [LinearEquiv.symm_apply_apply]

/-- The third component of a related triple, a half-spin action, also has determinant one. -/
theorem nativeTriality_det_C (g : OctRelatedTriple) : LinearEquiv.det g.C = 1 := by
  let t : OctRelatedTriple :=
    { A := g.C
      B := octConjEquiv.trans (g.B.trans octConjEquiv)
      C := g.A
      norm_A := g.norm_C
      norm_B := fun x => by
        change octNormSq (octConj (g.B (octConj x))) = _
        rw [octNormSq_conj, g.norm_B, octNormSq_conj]
      norm_C := g.norm_A
      product := fun x y => by
        change octMul (g.C x) (octConj (g.B (octConj y))) = _
        simpa only [octConj_conj] using g.cross01 x (octConj y) }
  exact nativeTriality_det_A t

/-- The second component of a related triple, a half-spin action, also has determinant one. -/
theorem nativeTriality_det_B (g : OctRelatedTriple) : LinearEquiv.det g.B = 1 :=
  nativeTriality_det_C g.swap12

/-- The group of related triples is compact real Spin(8). -/
noncomputable def nativeTrialitySpinEquiv : NativeSpinEight ≃* OctRelatedTriple :=
  MulEquiv.ofBijective nativeSpinTrialityHom
    ⟨nativeSpinTrialityHom_injective,
      fun g => nativeSpinTrialityHom_lifts_of_det g (nativeTriality_det_A g)⟩

theorem nativeTrialitySpinEquiv_apply (s : NativeSpinEight) :
    nativeTrialitySpinEquiv s = nativeSpinTrialityHom s := by
  rfl

/-- The same triality identification in the canonical compact real dimension-eight model. -/
def compactSpinEightTrialityEquiv : realCliffordSpinGroupZero 8 ≃* OctRelatedTriple :=
  octonionCliffordCoordinates.spinGroupEquiv.trans nativeTrialitySpinEquiv

end FiniteMemory.Lift
