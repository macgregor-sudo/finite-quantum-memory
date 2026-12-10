module

public import FiniteMemory.Jordan.NativeCubicGroup
public import FiniteMemory.Tools.ZariskiGroup
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-! Polynomial equations for the cubic stabilizer and the identity
component of the relative Zariski closure of the real Albert group. -/

@[expose] public section
noncomputable section

open FiniteMemory.Tools Module MvPolynomial Set
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.Native

local notation "E" => Glennie.Albert
local notation "GL" => ((End ℝ E)ˣ)

local instance : TopologicalSpace GL := endUnitTopology

local instance : IsTopologicalGroup GL := isTopologicalGroup_induced endUnitToContinuous

local instance : Nontrivial E := ⟨⟨data.unit, 0, isSimple.1⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)

local notation "ev" => fun (g : GL) => eval (matrixEntries (matrixUnit b g : Matrix ι ι ℝ))

private theorem cubicNorm_trace_polynomial (x : E) :
    cubicNorm x = (1 / 3 : ℝ) *
      (data.traceForm x (data.product.product x x) - data.trace x * data.traceForm x x +
        (1 / 2 : ℝ) * ((data.trace x) ^ 2 - data.traceForm x x) * data.trace x) := by
  rw [cubicNorm_eq_trace]
  change (1 / 3 : ℝ) * data.traceBilinForm x (cubicAdjugate x) = _
  have hunit : data.traceBilinForm x data.unit = data.trace x := by
    rw [EuclideanJordanData.traceBilinForm_apply, EuclideanJordanData.traceForm,
      data.product.commutative x data.unit, data.product.unit_left]
  simp only [cubicAdjugate, map_add, map_sub, map_smul, smul_eq_mul, hunit,
    EuclideanJordanData.traceBilinForm_apply]

theorem exists_eval_cubic_apply (x : E) :
    ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g : GL, ev g p = cubicNorm (g.val x) := by
  choose P hP using fun i : ι => exists_eval_end_apply b x (b.coord i)
  let S : MvPolynomial (ι × ι) ℝ := ∑ i, C (data.trace (b i)) * P i
  let Q : MvPolynomial (ι × ι) ℝ :=
    ∑ i, ∑ j, P i * (P j * C (data.traceForm (b j) (b i)))
  let T : MvPolynomial (ι × ι) ℝ :=
    ∑ i, ∑ j, ∑ k, P i * (P j * (P k * C (data.traceForm (b k) (data.product.product (b j) (b i)))))
  refine ⟨C (1 / 3 : ℝ) * (T - S * Q + C (1 / 2 : ℝ) * (S ^ 2 - Q) * S), fun g => ?_⟩
  let y := g.val x
  have hcoord (i : ι) : ev g (P i) = b.repr y i := hP i g
  have hs : ev g S = data.trace y := by
    simp only [S, map_sum, map_mul, eval_C, hcoord]
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hq : ev g Q = data.traceForm y y := by
    simp only [Q, map_sum, map_mul, eval_C, hcoord]
    conv_rhs => rw [← b.sum_repr y]
    change _ = data.traceBilinForm _ _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      EuclideanJordanData.traceBilinForm_apply, Finset.mul_sum]
  have ht : ev g T = data.traceForm y (data.product.product y y) := by
    simp only [T, map_sum, map_mul, eval_C, hcoord]
    conv_rhs => rw [← b.sum_repr y]
    change _ = data.traceBilinForm _ _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      EuclideanJordanData.traceBilinForm_apply, Finset.mul_sum]
  simp only [map_mul, map_sub, map_add, map_pow, eval_C, ht, hs, hq]
  exact (cubicNorm_trace_polynomial y).symm

theorem relativeZariskiClosure_le_cubicStabilizer {R : Set GL} (hR : R ⊆ cubicStabilizer) :
    relativeZariskiClosure b R ⊆ cubicStabilizer := by
  intro g hg x
  obtain ⟨p, hp⟩ := exists_eval_cubic_apply b x
  have he : ev g (p - C (cubicNorm x)) = 0 := by
    apply hg (p - C (cubicNorm x))
    rintro _ ⟨r, hr, rfl⟩
    rw [map_sub, eval_C, hp, hR hr x, sub_self]
  rw [map_sub, eval_C, hp, sub_eq_zero] at he
  exact he

theorem cubicStabilizer_relativeZariskiClosed :
    relativeZariskiClosure b (cubicStabilizer : Set GL) = cubicStabilizer :=
  subset_antisymm (relativeZariskiClosure_le_cubicStabilizer b Subset.rfl)
    (subset_relativeZariskiClosure _ _)

theorem relativeZariskiClosure_le_determinantOne {R : Set GL}
    (hR : R ⊆ EuclideanJordanData.determinantOne E) :
    relativeZariskiClosure b R ⊆ EuclideanJordanData.determinantOne E := by
  let p := Matrix.det (Matrix.mvPolynomialX ι ι ℝ)
  have hp (g : GL) : ev g p = LinearMap.det g.val := by
    rw [Matrix.eval_det_mvPolynomialX]
    change Matrix.det (LinearMap.toMatrix b b g.val) = _
    exact LinearMap.det_toMatrix b g.val
  intro g hg
  have he : ev g (p - 1) = 0 := by
    apply hg (p - 1)
    rintro _ ⟨r, hr, rfl⟩
    rw [map_sub, map_one, hp, EuclideanJordanData.mem_determinantOne.mp (hR hr), sub_self]
  apply EuclideanJordanData.mem_determinantOne.mpr
  rwa [map_sub, map_one, hp, sub_eq_zero] at he

theorem coneGroup_le_cubicStabilizer : data.coneGroup ≤ cubicStabilizer :=
  fun _ hg => (mem_cubicStabilizer_iff_mem_coneGroup hg.1).mpr hg

theorem cubicStabilizerComponent_eq_relativeZariskiComponent {R : Subgroup GL}
    (hR : R ≤ data.coneGroup) (hD : data.coneGroup ≤ relativeZariskiSubgroup b R) :
    cubicStabilizerComponent =
      (Subgroup.connectedComponentOfOne (relativeZariskiSubgroup b R)).map
        (relativeZariskiSubgroup b R).subtype := by
  let H := relativeZariskiSubgroup b R
  let K := (Subgroup.connectedComponentOfOne H).map H.subtype
  have hN : H ≤ cubicStabilizer :=
    relativeZariskiClosure_le_cubicStabilizer b (hR.trans coneGroup_le_cubicStabilizer)
  have hK : IsConnected (K : Set GL) := isConnected_identityComponent H
  change cubicStabilizerComponent = K
  refine le_antisymm ?_ (connected_subgroup_le_identityComponent hK ?_)
  · rw [← coneGroup_eq_cubicStabilizerComponent]
    exact connected_subgroup_le_identityComponent data.coneGroup_isConnected hD
  · rintro _ ⟨g, _, rfl⟩
    exact hN g.property

theorem coneGroup_le_relativeZariskiSubgroup_of_lie {R : Subgroup GL}
    (hLie : data.reducedStructureLie ≤ endLieAlgebra (relativeZariskiSubgroup b R)) :
    data.coneGroup ≤ relativeZariskiSubgroup b R := by
  rw [← data.expGeneratedGroup_eq_coneGroup isSimple, EuclideanJordanData.expGeneratedGroup,
    Subgroup.closure_le]
  rintro _ ⟨Z, hZ, rfl⟩
  change expEndUnit Z ∈ relativeZariskiSubgroup b R
  have hexp := (mem_endLieAlgebra (relativeZariskiSubgroup b R)
    (isClosed_relativeZariskiClosure b R) Z).mp (hLie hZ) 1
  simpa only [one_smul] using hexp

theorem relativeZariskiClosure_eq_coneGroupClosure_of_lie {R : Subgroup GL}
    (hR : R ≤ data.coneGroup)
    (hLie : data.reducedStructureLie ≤ endLieAlgebra (relativeZariskiSubgroup b R)) :
    relativeZariskiClosure b R = relativeZariskiClosure b data.coneGroup := by
  apply subset_antisymm (relativeZariskiClosure_mono b hR)
  intro g hg p hp
  apply hg p
  rintro _ ⟨k, hk, rfl⟩
  exact (coneGroup_le_relativeZariskiSubgroup_of_lie b hLie hk) p hp

theorem endLieAlgebra_cubicStabilizer_eq : endLieAlgebra cubicStabilizer = data.reducedStructureLie := by
  ext Z
  rw [mem_endLieAlgebra cubicStabilizer cubicStabilizer_isClosed]
  constructor
  · intro hZ
    rw [← data.endLieAlgebra_coneGroup_eq isSimple, mem_endLieAlgebra _ data.coneGroup_isClosed]
    intro t
    rw [coneGroup_eq_cubicStabilizerComponent]
    let f (u : ℝ) : cubicStabilizer := ⟨expEndUnit (u • Z), hZ u⟩
    have hf : Continuous f := (continuous_expEndUnit_smul Z).subtype_mk _
    have h0 : f 0 = 1 := by
      apply Subtype.ext
      change expEndUnit ((0 : ℝ) • Z) = 1
      rw [zero_smul, expEndUnit_zero]
    refine ⟨f t, (isPreconnected_range hf).subset_connectedComponent ⟨0, h0⟩ ⟨t, rfl⟩, rfl⟩
  · intro hZ t
    exact coneGroup_le_cubicStabilizer
      (data.exp_reducedStructureLie_mem_coneGroup isSimple (data.reducedStructureLie.smul_mem t hZ))

theorem endLieAlgebra_relativeZariskiSubgroup_eq {R : Subgroup GL}
    (hR : R ≤ data.coneGroup)
    (hLie : data.reducedStructureLie ≤ endLieAlgebra (relativeZariskiSubgroup b R)) :
    endLieAlgebra (relativeZariskiSubgroup b R) = data.reducedStructureLie := by
  refine le_antisymm ?_ hLie
  rw [← endLieAlgebra_cubicStabilizer_eq]
  intro Z hZ
  apply (mem_endLieAlgebra cubicStabilizer cubicStabilizer_isClosed Z).mpr
  intro t
  exact relativeZariskiClosure_le_cubicStabilizer b (hR.trans coneGroup_le_cubicStabilizer)
    ((mem_endLieAlgebra _ (isClosed_relativeZariskiClosure b R) Z).mp hZ t)

end FiniteMemory.Jordan.Native
