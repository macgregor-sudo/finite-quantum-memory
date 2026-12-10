module

public import FiniteMemory.Amplitudes.AlbertUnitClosure
public import FiniteMemory.Amplitudes.SimpleClosure
public import FiniteMemory.Jordan.NativeLieSimple

@[expose] public section
noncomputable section
namespace FiniteMemory.Albert
open AlbertSequential FiniteMemory.Jordan FiniteMemory.Tools FiniteMemory.Amplitudes Module Set Topology
local notation "GL" => (End ℝ Glennie.Albert)ˣ
local instance caseMenuTopology : TopologicalSpace GL := endUnitTopology
local instance caseMenuTopologicalGroup : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := Glennie.Albert))
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m : ℕ} (F : Fin m → UnsharpSetting)

theorem normalizedMenuGroup_le_coneGroup : normalizedMenuGroup F ≤ Native.data.coneGroup := by
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro _ ⟨a,rfl⟩
  exact centeredMultiplication_coneGroup ((F a.1).isAtom_atom a.2) _

theorem normalizedMenuGroup_dense {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Glennie.Albert)
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2)) :
    (Native.data.coneGroup : Set GL) ⊆ relativeZariskiClosure b (normalizedMenuGroup F) := by
  apply Native.coneGroup_le_relativeZariskiSubgroup_of_lie b
  apply menu_reducedLie_le_of_powers b _ (fun a : MenuLetter F => (F a.1).isAtom_atom a.2) hgen
    (normalizedMenuGroup F) (fun a => (F a.1).contrast a.2) (fun a => (F a.1).contrast_ne_zero a.2)
    (fun _ => 1) (fun _ => one_ne_zero)
  intro a
  rw [pow_one]
  exact Subgroup.subset_closure (mem_range_self a)

theorem menuClosure_cases
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2)) :
    DiscreteTopology (normalizedMenuGroup F).topologicalClosure ∨
      (normalizedMenuGroup F).topologicalClosure = Native.data.coneGroup := by
  let b := finBasis ℝ Glennie.Albert
  let : Nontrivial Glennie.Albert := ⟨⟨Native.data.unit,0,Native.isSimple.1⟩⟩
  let : LieAlgebra.IsSimple ℝ (endLieAlgebra Native.data.coneGroup) := by
    rw [Native.data.endLieAlgebra_coneGroup_eq Native.isSimple]
    exact Native.isSimple_reducedStructureLie
  exact closed_subgroup_discrete_or_eq_of_dense b _ _ (normalizedMenuGroup_le_coneGroup F)
    Native.data.coneGroup_isClosed (fun g hg => (Native.data.mem_coneGroup.mp hg).1)
    Native.data.coneGroup_isConnected (normalizedMenuGroup_dense F b hgen)

theorem menuClosure_eq_of_line
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2)) (T : ℝ → GL)
    (hmem : ∀ t, T t ∈ (normalizedMenuGroup F).topologicalClosure) (hc : Continuous T)
    (hne : T 1 ≠ T 0) : (normalizedMenuGroup F).topologicalClosure = Native.data.coneGroup := by
  rcases menuClosure_cases F hgen with h|h
  · let f (t : ℝ) : (normalizedMenuGroup F).topologicalClosure := ⟨T t,hmem t⟩
    have hf : Continuous f := hc.subtype_mk _
    exact False.elim (hne (congrArg Subtype.val (((IsLocallyConstant.iff_continuous f).mpr hf).apply_eq_of_preconnectedSpace 1 0)))
  · exact h

theorem centeredAtom_line_ne (p : Albert) (hp : IsAtom p) :
    expEndUnit (centeredMultiplication p 1) ≠ expEndUnit (centeredMultiplication p 0) := by
  let x := Native.coordinateEquiv p
  have hx := (Native.atom_iff p).mpr hp
  have he : centeredMultiplication p 1 x = (2/3 : ℝ) • x := by
    simp only [centeredMultiplication,one_smul,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,Native.data.product.unit_left]
    rw [show Native.data.product.product (Native.coordinateEquiv p) x = x from hx.1]
    module
  intro h
  have hv := congrArg (fun g : GL => g.val x) h
  simp only [centeredMultiplication,zero_smul,map_zero,expEndUnit_zero,Units.val_one,one_apply_eq_self] at hv
  change expEnd (centeredMultiplication p 1) x = x at hv
  rw [expEnd_apply_eigenvector _ _ _ he] at hv
  have hz : (Real.exp (2/3 : ℝ) - 1) • x = 0 := by rw [sub_smul,one_smul,hv,sub_self]
  exact (sub_ne_zero.mpr ((Real.one_lt_exp_iff.mpr (by norm_num : 0 < (2/3:ℝ))).ne')) ((smul_eq_zero.mp hz).resolve_right hx.2.1)

theorem binary_unit_of_setting (j : Fin m) (p : Albert) (hp : IsAtom p) (r : ℝ) (hr : 1<r)
    (h : F j = .binary p hp r hr) :
    expEndUnit (centeredMultiplication p (2*Real.log r)) ∈ normalizedMenuGroup F := by
  have hl (s : UnsharpSetting) (hs : s = F j) (o : s.Outcome) :
      expEndUnit (centeredMultiplication (s.atom o) (s.contrast o)) ∈ normalizedMenuGroup F := by
    subst s
    exact Subgroup.subset_closure (show normalizedMenuUnit F ⟨j,o⟩ ∈ range (normalizedMenuUnit F) from mem_range_self _)
  exact hl _ h.symm true

theorem binary_irrational_menu_eq
    (hgen : GeneratesAlbert (fun a : MenuLetter F => (F a.1).atom a.2)) (i j : Fin m)
    (p : Albert) (hp : IsAtom p) (r s : ℝ) (hr : 1<r) (hs : 1<s)
    (hi : F i = .binary p hp r hr) (hj : F j = .binary p hp s hs)
    (hirr : Irrational (Real.log r / Real.log s)) :
    (normalizedMenuGroup F).topologicalClosure = Native.data.coneGroup := by
  let T (t : ℝ) := expEndUnit (centeredMultiplication p t)
  apply menuClosure_eq_of_line F hgen T
    (binary_irrational_line F p hirr (binary_unit_of_setting F i p hp r hr hi) (binary_unit_of_setting F j p hp s hs hj)) _ (centeredAtom_line_ne p hp)
  simpa [T,centeredMultiplication] using continuous_expEndUnit_smul
    (Native.data.product.product (Native.coordinateEquiv p - (1/3:ℝ) • Native.data.unit))

end FiniteMemory.Albert
