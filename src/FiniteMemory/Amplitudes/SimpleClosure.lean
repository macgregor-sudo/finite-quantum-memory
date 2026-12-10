module

public import FiniteMemory.Amplitudes.ConjugationClosure
public import FiniteMemory.Jordan.ConeGroupEquality
public import Mathlib.Algebra.Lie.Semisimple.Basic

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open FiniteMemory.Tools Module Set Topology NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "GL" => (End ℝ V)ˣ
local instance closureSubgroupTopology : TopologicalSpace GL := endUnitTopology
local instance closureSubgroupTopologicalGroup : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := V))
local instance : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
local instance : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _

private theorem exp_conjugation (g : GL) (X : End ℝ V) :
    expEndUnit (g.val * X * g⁻¹.val) = g * expEndUnit X * g⁻¹ := by
  apply (endUnitToContinuous (V := V)).injective
  apply Units.ext
  let e := End.toContinuousLinearMap (𝕜 := ℝ) V
  change exp (e (g.val * X * g⁻¹.val)) = (endUnitToContinuous g).val * exp (e X) * (endUnitToContinuous g)⁻¹.val
  rw [map_mul,map_mul]
  exact exp_units_conj (endUnitToContinuous g) (e X)

private theorem conjugates_lie_self (K : Subgroup GL) (hk : IsClosed (K : Set GL))
    (g : GL) (hg : g ∈ K) (X : End ℝ V) (hx : X ∈ endLieAlgebra K) :
    g.val * X * g⁻¹.val ∈ endLieAlgebra K := by
  apply (mem_endLieAlgebra K hk _).mpr
  intro t
  rw [← smul_mul_assoc,← mul_smul_comm,exp_conjugation]
  exact K.mul_mem (K.mul_mem hg ((mem_endLieAlgebra K hk _).mp hx t)) (K.inv_mem hg)

private theorem lie_mem_of_line_conjugation (W : Submodule ℝ (End ℝ V)) (Y X : End ℝ V)
    (h : ∀ t : ℝ, (expEndUnit (t • Y)).val * X * (expEndUnit (t • Y))⁻¹.val ∈ W) :
    Y*X-X*Y ∈ W := by
  let e := End.toContinuousLinearMap (𝕜 := ℝ) V
  let A := e Y
  let B := e X
  let W' := W.map e.toLinearMap
  let F (t : ℝ) := exp (t • A) * B * exp (t • (-A))
  have hm (t : ℝ) : F t ∈ W' := by
    refine ⟨_,h t,?_⟩
    change e (_ * _ * _) = _
    rw [map_mul,map_mul,← expEndUnit_neg]
    simp [F,A,B,e,coe_expEndUnit,expEnd]
  have hA (Z : V →L[ℝ] V) : HasDerivAt (fun t : ℝ => exp (t • Z)) Z 0 := by
    simpa using hasDerivAt_exp_smul_const Z (0:ℝ)
  have hd : HasDerivAt F (A*B-B*A) 0 := by
    change HasDerivAt ((fun t : ℝ => exp (t • A) * B) * fun t : ℝ => exp (t • (-A))) (A*B-B*A) 0
    simpa [F,sub_eq_add_neg] using ((hA A).mul_const B).mul (hA (-A))
  have ht : A*B-B*A ∈ W' := by
    apply W'.isClosed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
    exact Filter.Eventually.of_forall fun t => by
      rw [slope_def_module]; exact W'.smul_mem _ (W'.sub_mem (hm t) (hm 0))
  obtain ⟨z,hz,he⟩ := ht
  have he' : z = Y*X-X*Y := e.injective (by simpa [A,B,map_sub,map_mul] using he)
  exact he' ▸ hz

theorem closed_subgroup_discrete_or_eq_of_dense {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ V) (R G : Subgroup GL) (hRG : R ≤ G) (hG : IsClosed (G : Set GL))
    (hd : ∀ g ∈ G, LinearMap.det (g : End ℝ V) = 1)
    (hconn : IsConnected (G : Set GL)) (hdense : (G : Set GL) ⊆ relativeZariskiClosure b R)
    [LieAlgebra.IsSimple ℝ (endLieAlgebra G)] :
    DiscreteTopology R.topologicalClosure ∨ R.topologicalClosure = G := by
  let K := R.topologicalClosure
  let W := endLieAlgebra K
  let A := endLieAlgebra G
  have hk : IsClosed (K : Set GL) := Subgroup.isClosed_topologicalClosure _
  have hkg : K ≤ G := closure_minimal hRG hG
  have hwa : W ≤ A := fun X hx => (mem_endLieAlgebra G hG _).mpr
    fun t => hkg ((mem_endLieAlgebra K hk _).mp hx t)
  have hnormal (g : GL) (hg : g ∈ G) (X : End ℝ V) (hx : X ∈ W) : g.val*X*g⁻¹.val ∈ W :=
    conjugates_submodule_of_zariski b R W.toSubmodule (fun r hr => hd r (hRG hr))
      (fun r hr => conjugates_lie_self K hk r (Subgroup.le_topologicalClosure _ hr))
      g (hdense hg) (hd g hg) X hx
  let I : LieIdeal ℝ A := {
    toSubmodule := W.toSubmodule.comap A.subtype
    lie_mem := by
      intro Y X hx
      apply lie_mem_of_line_conjugation W.toSubmodule Y.val X.val
      exact fun t => hnormal _ ((mem_endLieAlgebra G hG _).mp Y.property t) _ hx }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hi|hi
  · left
    apply discreteTopology_of_isOpen_singleton_one
    apply isOpen_iff_mem_nhds.mpr
    rintro g (rfl : g = 1)
    filter_upwards [eventually_exists_expEndUnit_in_subgroup K hk] with g hg
    obtain ⟨Y,hY,he⟩ := hg
    have hy : (⟨Y,hwa hY⟩ : A) ∈ I := hY
    rw [hi] at hy
    have hz : Y = 0 := congrArg Subtype.val (show (⟨Y,hwa hY⟩ : A) = 0 from hy)
    exact Subtype.ext (by simpa [hz,expEndUnit_zero] using he.symm)
  · right
    apply le_antisymm hkg
    let H := K.comap G.subtype
    let : ConnectedSpace G := isConnected_iff_connectedSpace.mp hconn
    have hnear : (H : Set G) ∈ 𝓝 (1 : G) := by
      filter_upwards [eventually_exists_expEndUnit_in_subgroup G hG] with g hg
      obtain ⟨Y,hY,he⟩ := hg
      have hw : (⟨Y,hY⟩ : A) ∈ I := hi ▸ LieSubmodule.mem_top _
      change Y ∈ endLieAlgebra K at hw
      change g.val ∈ K
      rw [← he]
      simpa only [one_smul] using (mem_endLieAlgebra K hk _).mp hw 1
    have hopen := H.isOpen_of_mem_nhds hnear
    have hall := IsClopen.eq_univ ⟨H.isClosed_of_isOpen hopen,hopen⟩ ⟨1,H.one_mem⟩
    intro g hg
    change (⟨g,hg⟩ : G) ∈ (H : Set G)
    rw [hall]
    trivial

end FiniteMemory.Amplitudes
