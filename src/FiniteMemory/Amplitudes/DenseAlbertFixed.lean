module

public import FiniteMemory.Amplitudes.DenseAlbert
public import FiniteMemory.Corner.Compression

@[expose] public section
noncomputable section
open AlbertSequential FiniteMemory.Tools FiniteMemory.Jordan Module

namespace FiniteMemory.LinearModel

variable {A V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {p : WordLaw A} (L : LinearModel p V) (e : V ≃ₗ[ℝ] W)

def changeBasisModel : LinearModel p W where
  letter := (e.conjAlgEquiv ℝ).toMonoidHom ∘ L.letter
  start := e L.start
  readout := L.readout.comp e.symm.toLinearMap
  eval w := by
    rw [← map_wordMap]
    simpa [LinearEquiv.conjAlgEquiv_apply] using L.eval w

theorem changeBasisModel_word (w : List A) :
    (L.changeBasisModel e).wordMap w = (e.conjAlgEquiv ℝ) (L.wordMap w) :=
  (map_wordMap (e.conjAlgEquiv ℝ).toMonoidHom L.letter w).symm

theorem changeBasisModel_minimal (h : L.Minimal) : (L.changeBasisModel e).Minimal := by
  constructor
  · have he : (L.changeBasisModel e).reachable = L.reachable.map e.toLinearMap := by
      rw [reachable,reachable,Submodule.map_span]
      congr 1
      rw [← Set.range_comp]
      congr 1
      funext w
      rw [L.changeBasisModel_word e w]
      simp [LinearEquiv.conjAlgEquiv_apply,changeBasisModel]
    rw [he,h.1,Submodule.map_top,e.range]
  · let f : Dual ℝ V ≃ₗ[ℝ] Dual ℝ W := e.symm.dualMap
    have he : (L.changeBasisModel e).observable = L.observable.map f.toLinearMap := by
      rw [observable,observable,Submodule.map_span]
      congr 1
      rw [← Set.range_comp]
      congr 1
      funext w
      rw [L.changeBasisModel_word e w]
      ext z
      simp [LinearEquiv.conjAlgEquiv_apply,changeBasisModel,f]
    rw [he,h.2,Submodule.map_top,f.range]

end FiniteMemory.LinearModel

namespace FiniteMemory.Chains

open FiniteMemory.Albert

def nineLetterHilbertModel := nineLetterModel.changeBasisModel Native.coordinateEquiv

theorem nineLetterHilbertModel_minimal : nineLetterHilbertModel.Minimal :=
  nineLetterModel.changeBasisModel_minimal _ nineLetter_minimal

theorem nineLetterHilbertModel_word (w : List NineLetter) :
    nineLetterHilbertModel.wordMap w.reverse = (hilbertFutureMap w).toLinearMap := by
  rw [nineLetterHilbertModel, LinearModel.changeBasisModel_word]
  rfl

theorem exists_nineLetter_fixedSemigroup {d : ℕ} (C : CPRealization nineLetterLaw d) :
    ∃ (r : ℕ) (D : QuotientDatum r Glennie.Albert) (P : IntertwiningSemigroup D),
      ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ c : ℝ, 0 < c →
        c • (hilbertFutureMap w).toLinearMap ∈ P.projected := by
  obtain ⟨T⟩ := exists_compressedRealization C nineLetterHilbertModel nineLetterHilbertModel_minimal
  refine ⟨T.dim,T.datum,T.semigroup,fun w _ _ c hc => ?_⟩
  rw [T.projected_eq,← nineLetterHilbertModel_word]
  exact nineLetterHilbertModel.smul_wordMap_mem_closedWordSemigroup _ hc

end FiniteMemory.Chains
