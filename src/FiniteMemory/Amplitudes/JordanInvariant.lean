module

public import FiniteMemory.Amplitudes.IrreducibleJordan
public import FiniteMemory.Jordan.NativeInnerDerivations

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module Set
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (J : EuclideanJordanData E)

theorem reducedLie_le_of_contains_centered (hJ : J.IsSimple) (H : LieSubalgebra ℝ (End ℝ E))
    (hH : ∀ x, J.product.product (J.traceZeroPart x) ∈ H) : J.reducedStructureLie ≤ H := by
  have hD := J.derivations_le_of_contains_inner hJ H (fun x y => by
    have hh := H.lie_mem (hH x) (hH y)
    have hu : J.product.product J.unit = 1 := LinearMap.ext J.product.unit_left
    simp only [J.traceZeroPart_apply,map_sub,map_smul,hu,sub_lie,lie_sub,smul_lie,lie_smul] at hh
    simpa [Ring.lie_def] using hh)
  intro Z hZ
  obtain ⟨D,x,hd,hx,rfl⟩ := J.mem_reducedStructureLie.mp hZ
  exact H.add_mem (hD hd) (by simpa [J.traceZeroPart_of_trace_zero hx] using hH x)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem mapsTo_of_idempotents (hJ : J.IsSimple) (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (W : Submodule ℂ V)
    (hi : ∀ p, J.product.product p p = p → Set.MapsTo (J.representationCandidate hJ s p) W W) :
    ∀ Z, Set.MapsTo (s Z) W W := by
  let W' := W.restrictScalars ℝ
  let H : LieSubalgebra ℝ J.reducedStructureLie := {
    carrier := {Z | Set.MapsTo (s Z) W W}
    zero_mem' := by intro v _; simp
    add_mem' := by intro Z Y hZ hY v hv; simp only [map_add,LinearMap.add_apply]; exact W.add_mem (hZ hv) (hY hv)
    smul_mem' := by intro t Z hZ v hv; simp only [map_smul,LinearMap.smul_apply]; exact W'.smul_mem t (hZ hv)
    lie_mem' := by
      intro Z Y hZ hY v hv
      rw [s.map_lie,Ring.lie_def]
      exact W.sub_mem (hZ (hY hv)) (hY (hZ hv)) }
  have hphi (x : E) : Set.MapsTo (J.representationCandidate hJ s x) W W := by
    obtain ⟨n,F,a,hx⟩ := J.spectral_resolution x
    intro v hv
    rw [hx,map_sum,LinearMap.sum_apply]
    apply W.sum_mem
    intro i _
    rw [map_smul,LinearMap.smul_apply]
    exact W'.smul_mem _ (hi _ (F.isAtom i).1 hv)
  have hcent (x : E) : J.centeredMultiplication hJ x ∈ H := by
    intro v hv
    have h := hphi x hv
    rw [J.representationCandidate_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply] at h
    have h2 := W.sub_mem h (W'.smul_mem (J.unitCoefficient x) hv)
    change _ + _ - (J.unitCoefficient x) • v ∈ W at h2
    rw [show (1 : End ℂ V) v = v from rfl,add_sub_cancel_right] at h2
    have half := W'.smul_mem (1/2:ℝ) h2
    change _ ∈ W'
    simpa [smul_smul] using half
  have hh := J.reducedLie_le_of_contains_centered hJ (H.map J.reducedStructureLie.incl)
    (fun x => ⟨J.centeredMultiplication hJ x,hcent x,rfl⟩)
  intro Z
  obtain ⟨Y,hY,he⟩ := hh Z.property
  have hh' : Y = Z := Subtype.ext he
  exact hh' ▸ hY

end FiniteMemory.Jordan.EuclideanJordanData
