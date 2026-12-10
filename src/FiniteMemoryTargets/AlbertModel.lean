module

public import FiniteMemoryTargets.WordCoordinates

/-! The three octonionic frames of the statement interface give a minimal Zariski-dense
quasi-realization whose letter operators are positive multiples of elements of `G`. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Albert FiniteMemory.Chains FiniteMemory.Jordan FiniteMemory.Tools Module

private theorem albertBasis_square (x : Glennie.Albert) :
    albertBasis.toBasis.equivFun x ∈ squares albertJordanSpace ↔ x ∈ Native.data.cone := by
  let e := albertBasis.toBasis.equivFun
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨e.symm y,e.injective ?_⟩
    exact hy.symm
  · rintro ⟨y,rfl⟩
    refine ⟨e y,?_⟩
    change e (Native.data.product.product (e.symm (e y)) (e.symm (e y))) = _
    rw [e.symm_apply_apply]

private theorem all_exponentWords_mem (w : List Letter) :
    (exponentWord w : AlbertEnd) ∈ nineLetterHilbertModel.closedWordSemigroup := by
  let t := nineLetterExponentScalar ^ w.length
  have ht : 0 < t := pow_pos nineLetterExponentScalar_pos _
  have h := nineLetterHilbertModel.smul_wordMap_mem_closedWordSemigroup w.reverse (inv_pos.mpr ht)
  rw [nineLetterHilbertModel_word,hilbertFutureMap_eq_exponentWord] at h
  change t⁻¹ • (t • (exponentWord w : AlbertEnd)) ∈ _ at h
  simpa [smul_smul,ht.ne'] using h

theorem actualNineLetter_dense (b : Module.Basis (Fin 27) ℝ Glennie.Albert) :
    nineLetterHilbertModel.DenseWordUnitsIn b Native.data.coneGroup := by
  apply nineLetter_coneGroup_le_inter_of_powers b nineLetterHilbertModel.wordUnits
    (fun _ => 1) (fun _ => by decide)
  intro a
  rw [pow_one]
  obtain ⟨w,hw⟩ := exists_exponentWord_eq_inverse a
  have ha := all_exponentWords_mem [a]
  have hi := all_exponentWords_mem w
  rw [hw] at hi
  exact ⟨by simpa [exponentWord] using ha,hi⟩

theorem albert_model_data : ∃ (J : JordanSpace 27) (M : Model Letter 27), isAlbert J ∧
    models M record J ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup J, M.letter a = c • g := by
  let b := albertBasis.toBasis
  let L := nineLetterHilbertModel
  let M := modelCoordinates L b
  have hm := modelCoordinates_minimal L b nineLetterHilbertModel_minimal
  refine ⟨albertJordanSpace,M,albertJordanSpace_isAlbert,?_,?_⟩
  · refine ⟨(record_eq []).trans nineLetterLaw.empty,fun w => ?_,hm.1,hm.2,?_⟩
    · rw [record_eq]
      exact ⟨nineLetterLaw.nonneg w,modelCoordinates_probability L b w⟩
    · exact (coordinate_density L b albertBasis_square).mp (actualNineLetter_dense b)
  · intro a
    refine ⟨nineLetterExponentScalar,nineLetterExponentScalar_pos,(matrixUnit b (nineLetterExponentUnit a) : EndR 27),
      (coordinate_coneGroup b albertBasis_square _).mp (nineLetterExp_mem_coneGroup a),?_⟩
    have h := (nineLetterHilbertModel_word [a]).trans (hilbertFutureMap_eq_exponentWord [a])
    have ha : L.letter a = nineLetterExponentScalar • (nineLetterExponentUnit a : AlbertEnd) := by
      simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,LinearModel.wordMap,wordMap_singleton,
        List.length_singleton,pow_one,exponentWord,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one] using h
    change (LinearMap.toMatrixAlgEquiv b) (L.letter a) = _
    rw [ha,map_smul]
    rfl

end FiniteMemoryTargets
