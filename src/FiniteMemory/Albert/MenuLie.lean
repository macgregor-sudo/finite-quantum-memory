module

public import FiniteMemory.Albert.NormalizedFilter
public import FiniteMemory.Jordan.RepresentationCandidate
public import FiniteMemory.Jordan.NativeInnerDerivations

/-! Jordan generation by atoms and the Lie algebra of the set of settings. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential FiniteMemory.Jordan Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Propagation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local notation "L" => J.product.product
local notation "C" => J.product.product.comp J.traceZeroPart

private theorem center_bracket (x y : E) : ⁅C x, C y⁆ = ⁅L x, L y⁆ := by
  have hu : L J.unit = 1 := LinearMap.ext J.product.unit_left
  simp only [LinearMap.comp_apply, J.traceZeroPart_apply, map_sub, map_smul, hu,
    sub_lie, lie_sub, smul_lie, lie_smul]
  simp [Ring.lie_def]

private theorem derivation_bracket (a b : E) : J.IsDerivation ⁅L a, L b⁆ :=
  J.innerDerivation_mem a b

private theorem derivation_center {D : End ℝ E} (hD : J.IsDerivation D) (x : E) :
    ⁅D, C x⁆ = C (D x) := by
  simp only [LinearMap.comp_apply, J.derivation_commutator hD]
  rw [J.traceZeroPart_apply, map_sub, map_smul, J.derivation_unit hD, smul_zero, sub_zero,
    J.traceZeroPart_of_trace_zero (J.derivation_trace hD x)]

private theorem atom_double_bracket {p z : E} (hp : L p p = p) {r : ℝ}
    (hQ : J.product.quadraticRepresentation p z = r • p) :
    C (L p z) = r • C p - (2 : ℝ) • ⁅⁅C p, C z⁆, C p⁆ := by
  have heq : L p z = r • p - (2 : ℝ) • ⁅L p, L z⁆ p := by
    simp only [J.product.quadraticRepresentation_apply, hp] at hQ
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, hp,
      J.product.commutative z p]
    linear_combination (norm := module) hQ
  rw [center_bracket J, derivation_center J (derivation_bracket J p z)]
  rw [heq, map_sub, map_smul, map_smul]

private theorem center_mem_of_generators {ι : Type*} (p : ι → E)
    (hp : ∀ i, L (p i) (p i) = p i)
    (hQ : ∀ i z, ∃ r : ℝ, J.product.quadraticRepresentation (p i) z = r • p i)
    (hgen : ∀ S : Submodule ℝ E, J.unit ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, L a b ∈ S) → (∀ i, p i ∈ S) → ∀ x, x ∈ S)
    (hJ : J.IsSimple) (H : LieSubalgebra ℝ (End ℝ E))
    (hH : ∀ i, C (p i) ∈ H) (x : E) : C x ∈ H := by
  let M : Submodule ℝ E := H.toSubmodule.comap C
  have hmem (x : E) : x ∈ M ↔ C x ∈ H := Iff.rfl
  have hun : J.unit ∈ M := by
    rw [hmem]
    have h0 : J.traceZeroPart J.unit = 0 := by
      rw [J.traceZeroPart_apply, J.unitCoefficient_apply,
        inv_mul_cancel₀ (J.trace_unit_ne_zero hJ), one_smul, sub_self]
    simpa only [LinearMap.comp_apply, h0, map_zero] using H.zero_mem
  have hD (a b c : E) (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) :
      C (⁅L a, L b⁆ c) ∈ H := by
    rw [← derivation_center J (derivation_bracket J a b), ← center_bracket J]
    exact H.lie_mem (H.lie_mem ((hmem a).mp ha) ((hmem b).mp hb)) ((hmem c).mp hc)
  let S : Submodule ℝ E :=
    { carrier := {a | ∀ c ∈ M, L a c ∈ M}
      zero_mem' := by intro c _; simp
      add_mem' := by
        intro a b ha hb c hc
        simp only [map_add, LinearMap.add_apply]
        exact M.add_mem (ha c hc) (hb c hc)
      smul_mem' := by
        intro r a ha c hc
        simp only [map_smul, LinearMap.smul_apply]
        exact M.smul_mem r (ha c hc) }
  have hright (a : E) : L a J.unit = a := by
    rw [J.product.commutative, J.product.unit_left]
  have hunit : J.unit ∈ S := by
    intro c hc
    rwa [J.product.unit_left]
  have hprod : ∀ a ∈ S, ∀ b ∈ S, L a b ∈ S := by
    intro a ha b hb c hc
    change ∀ x ∈ M, L a x ∈ M at ha
    change ∀ x ∈ M, L b x ∈ M at hb
    have ha' : a ∈ M := by simpa only [hright] using ha J.unit hun
    have hb' : b ∈ M := by simpa only [hright] using hb J.unit hun
    apply (hmem _).mpr
    have hbc := (hmem _).mp (ha _ (hb c hc))
    have hidentity : L (L a b) c = L a (L b c) - ⁅L a, L c⁆ b := by
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
      rw [J.product.commutative b c, J.product.commutative (L a b) c]
      abel
    rw [hidentity, map_sub]
    exact H.toSubmodule.sub_mem hbc (hD a c b ha' hc hb')
  have hS (i : ι) : p i ∈ S := by
    intro c hc
    obtain ⟨r,hr⟩ := hQ i c
    apply (hmem _).mpr
    rw [atom_double_bracket J (hp i) hr]
    exact H.toSubmodule.sub_mem (H.smul_mem _ (hH i))
      (H.smul_mem _ (H.lie_mem (H.lie_mem (hH i) ((hmem _).mp hc)) (hH i)))
  have hx : x ∈ S := hgen S hunit hprod hS x
  change ∀ c ∈ M, L x c ∈ M at hx
  apply (hmem x).mp
  simpa only [hright] using hx J.unit hun

end Propagation

private theorem center_one_atom {p : Albert} (hp : IsAtom p) :
    (Native.data.product.product.comp Native.data.traceZeroPart) (Native.coordinateEquiv p) =
      centeredMultiplication p 1 := by
  have htr : Native.data.trace Native.data.unit = (3 : ℝ) :=
    Native.data.trace_unit_eq_frame_size Native.standardFrame
  simp only [LinearMap.comp_apply, Native.data.traceZeroPart_apply,
    Native.data.unitCoefficient_apply, htr, Native.map_trace, hp.2, mul_one,
    centeredMultiplication, one_smul, one_div]

set_option maxHeartbeats 500000 in
/-- All centered multiplications are in any Lie algebra containing the
centered multiplications of a Jordan-generating family of atoms. -/
theorem centeredMultiplications_mem_of_generates {ι : Type*} (p : ι → Albert)
    (hp : ∀ i, IsAtom (p i)) (hgen : GeneratesAlbert p)
    (H : LieSubalgebra ℝ (End ℝ Glennie.Albert))
    (hH : ∀ i, centeredMultiplication (p i) 1 ∈ H)
    (x : Glennie.Albert) :
    (Native.data.product.product.comp Native.data.traceZeroPart) x ∈ H := by
  let φ := Native.coordinateEquiv
  refine center_mem_of_generators Native.data (φ ∘ p) ?_ ?_ ?_ Native.isSimple H ?_ x
  · intro i
    change Native.data.product.product (φ (p i)) (φ (p i)) = φ (p i)
    rw [← Native.map_product, (hp i).1]
  · intro i z
    refine ⟨tracePairing (p i) (Native.coordinateEquiv.symm z), ?_⟩
    simp only [Function.comp_apply]
    have h := Native.map_quadratic (p i) (Native.coordinateEquiv.symm z)
    rw [Native.coordinateEquiv.apply_symm_apply] at h
    rw [← h, AlbertSequential.quadraticMap_atom _ _ (hp i), map_smul]
  · intro S hue hprod hatom z
    let B : NativeJordanSubalgebra :=
      { carrier := S.comap φ.toLinearMap
        unit_mem := by
          change Native.coordinateEquiv albertUnit ∈ S
          rw [Native.map_unit]
          exact hue
        product_mem := by
          intro a ha b hb
          change φ (jordanMul a b) ∈ S
          rw [Native.map_product]
          exact hprod (φ a) ha (φ b) hb }
    have hz : φ.symm z ∈ B.carrier := hgen (φ.symm z) B hatom
    change φ (φ.symm z) ∈ S at hz
    rwa [φ.apply_symm_apply] at hz
  · intro i
    rw [show (φ ∘ p) i = φ (p i) from rfl, center_one_atom (hp i)]
    exact hH i

/-- The same Lie algebra contains every inner derivation. -/
theorem innerDerivations_mem_of_generates {ι : Type*} (p : ι → Albert)
    (hp : ∀ i, IsAtom (p i)) (hgen : GeneratesAlbert p)
    (H : LieSubalgebra ℝ (End ℝ Glennie.Albert))
    (hH : ∀ i, centeredMultiplication (p i) 1 ∈ H)
    (x y : Glennie.Albert) : Native.data.product.innerDerivation x y ∈ H := by
  change ⁅Native.data.product.product x, Native.data.product.product y⁆ ∈ H
  rw [← center_bracket Native.data]
  exact H.lie_mem (centeredMultiplications_mem_of_generates p hp hgen H hH x)
    (centeredMultiplications_mem_of_generates p hp hgen H hH y)

/-- Every Lie algebra containing the centered multiplications of a
Jordan-generating atom family contains the full reduced structure Lie algebra. -/
theorem reducedStructureLie_le_of_generates {ι : Type*} (p : ι → Albert)
    (hp : ∀ i, IsAtom (p i)) (hgen : GeneratesAlbert p)
    (H : LieSubalgebra ℝ (End ℝ Glennie.Albert))
    (hH : ∀ i, centeredMultiplication (p i) 1 ∈ H) :
    Native.data.reducedStructureLie ≤ H := by
  have hM := centeredMultiplications_mem_of_generates p hp hgen H hH
  have hD : Native.data.derivations ≤ H := by
    apply Native.derivations_le_of_contains_inner
    intro x y
    rw [← center_bracket Native.data]
    exact H.lie_mem (hM x) (hM y)
  intro X hX
  obtain ⟨D,x,hder,htrace,rfl⟩ := Native.data.mem_reducedStructureLie.mp hX
  apply H.add_mem (hD hder)
  have hx := hM x
  rw [LinearMap.comp_apply, Native.data.traceZeroPart_of_trace_zero htrace] at hx
  exact hx

end FiniteMemory.Albert
