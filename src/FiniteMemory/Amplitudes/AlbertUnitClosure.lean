module

public import FiniteMemory.Amplitudes.MenuClosure

@[expose] public section
noncomputable section
namespace FiniteMemory.Albert
open AlbertSequential FiniteMemory.Jordan FiniteMemory.Tools FiniteMemory.Amplitudes Module Set Topology
local notation "GL" => (End ℝ Glennie.Albert)ˣ
local instance : TopologicalSpace GL := endUnitTopology
local instance : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := Glennie.Albert))

variable {m : ℕ} (F : Fin m → UnsharpSetting)

def normalizedMenuUnit (a : MenuLetter F) : GL :=
  expEndUnit (centeredMultiplication ((F a.1).atom a.2) ((F a.1).contrast a.2))

def normalizedMenuGroup : Subgroup GL := Subgroup.closure (range (normalizedMenuUnit F))

theorem menuUnitClosure (γ : Fin m → ℝ) (hγ : ∀ j, 0 < γ j) {p : WordLaw (MenuLetter F)}
    (M : LinearModel p Albert) (hM : ∀ a, M.letter a = γ a.1 • conditionalMenuLetter F a) :
    let N := M.changeBasisModel Native.coordinateEquiv
    {g : GL | g.val ∈ N.closedWordSemigroup ∧ g ∈ Native.data.coneGroup} =
      ((normalizedMenuGroup F).topologicalClosure : Set GL) ∧
    N.wordUnits ⊓ Native.data.coneGroup = (normalizedMenuGroup F).topologicalClosure := by
  let N := M.changeBasisModel Native.coordinateEquiv
  have hw := submenu_exponential_word_witnesses F γ hγ M id hM
  apply normalized_word_group_closure N (normalizedMenuUnit F)
  · intro a
    obtain ⟨c,hc,he⟩ := (hw a).2.1
    exact ⟨c,hc,by simpa [normalizedMenuUnit,LinearModel.wordMap] using he⟩
  · intro a
    obtain ⟨w,c,hc,he⟩ := (hw a).2.2
    exact ⟨c,w,hc,he⟩
  · exact Native.data.coneGroup_isClosed
  · exact fun g hg => (Native.data.mem_coneGroup.mp hg).1
  · exact fun a => centeredMultiplication_coneGroup ((F a.1).isAtom_atom a.2) _
  · let : Nontrivial Glennie.Albert := ⟨⟨Native.data.unit,0,Native.isSimple.1⟩⟩
    exact Module.finrank_pos.ne'

theorem binary_irrational_line (p : Albert) {r r' : ℝ}
    (hirr : Irrational (Real.log r / Real.log r'))
    (hr : expEndUnit (centeredMultiplication p (2*Real.log r)) ∈ normalizedMenuGroup F)
    (hr' : expEndUnit (centeredMultiplication p (2*Real.log r')) ∈ normalizedMenuGroup F) :
    ∀ t : ℝ, expEndUnit (centeredMultiplication p t) ∈ (normalizedMenuGroup F).topologicalClosure := by
  let X := centeredMultiplication p 1
  have hx (t : ℝ) : centeredMultiplication p t = t • X := by simp [centeredMultiplication,X]
  simp only [hx] at hr hr' ⊢
  apply exponentialLine_of_irrational_periods _ (Subgroup.isClosed_topologicalClosure _) X
    (a := 2*Real.log r) (b := 2*Real.log r')
  · rwa [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · exact Subgroup.le_topologicalClosure _ hr
  · exact Subgroup.le_topologicalClosure _ hr'

end FiniteMemory.Albert
