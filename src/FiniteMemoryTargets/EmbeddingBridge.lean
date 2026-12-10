module

public import FiniteMemoryTargets.PublicModel
public import FiniteMemoryTargets.DynamicsBridge
public import FiniteMemory.Stationary.Criterion
public import FiniteMemory.Stationary.TraceNormalization

/-! Identify a faithful unital matrix Jordan representation and a normalized stationary CP
realization in the statement interface and in the library, without assuming that a CP realization is
already normalized. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open AlbertSequential FiniteMemory FiniteMemory.Jordan Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator ComplexStarModule
set_option backward.isDefEq.respectTransparency false

theorem double_eq_iff_half {V : Type*} [AddCommGroup V] [Module ℝ V] (x y : V) :
    (2 : ℕ) • x = y ↔ x = (1/2 : ℝ) • y := by
  constructor
  · intro h
    rw [← h,two_smul,← two_smul ℝ,smul_smul]
    norm_num
  · intro h
    rw [h,two_smul,← add_smul]
    norm_num

theorem public_embedding_iff {N d} (Q : JordanSpace N) :
    (∃ φ, jordanRep (d := d) Q φ) ↔ Nonempty (FaithfulHermitianJordanEmbedding (publicData Q).product d) := by
  let e := (publicBasis N).equivFun
  constructor
  · rintro ⟨f,hi,hu,hh,hm⟩
    refine ⟨⟨f.comp e.toLinearMap,hi.comp e.injective,fun x => hh (e x),?_,?_⟩⟩
    · exact (congrArg f (publicData_unit Q)).trans hu
    · intro x y
      exact (congrArg f (publicData_product Q x y)).trans ((double_eq_iff_half _ _).mp (hm _ _))
  · rintro ⟨j⟩
    refine ⟨j.map.comp e.symm.toLinearMap,j.injective.comp e.symm.injective,?_,
      fun x => j.hermitian (e.symm x),?_⟩
    · change j.map (e.symm Q.e) = _
      rw [← publicData_unit Q,e.symm_apply_apply,j.unit]
    · intro x y
      apply (double_eq_iff_half _ _).mpr
      change j.map (e.symm (Q.mul x y)) =
        (1/2:ℝ) • (j.map (e.symm x) * j.map (e.symm y) + j.map (e.symm y) * j.map (e.symm x))
      rw [← j.jordan]
      congr 1


theorem stationaryDevice_of_native {A : Type*} [Fintype A] {p : WordLaw A} {d : ℕ}
    (C : CPRealization p d) (hn : C.Normalized) (hs : C.Stationary) : stationaryDevice p d := by
  choose K hK using fun a => (C.letter_cp a).exists_kraus
  have hk (a : A) (y : Mat d) : C.letter a y = applyK (K a) y := hK a y
  refine ⟨C.start,K,C.start_psd,Complex.ext C.start_trace (Complex.nonneg_iff.mp C.start_psd.trace_nonneg).2.symm,
    ?_,?_,?_⟩
  · funext w
    change (w.foldl _ C.start).trace.re = p w
    rw [device_fold K C.letter hk]
    exact C.realizes w
  · intro Y
    simpa only [_root_.sum_apply,Matrix.trace_sum,hk] using C.complex_trace_normalized hn Y
  · simpa only [CPRealization.Stationary,hk] using hs

end FiniteMemoryTargets
