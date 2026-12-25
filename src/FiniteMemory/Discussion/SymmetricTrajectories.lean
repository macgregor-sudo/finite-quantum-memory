module

public import FiniteMemory.Discussion.PureTrajectories
public import FiniteMemory.Jordan.OrderUnit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open scoped BigOperators
open Module FiniteMemory.Jordan FiniteMemory.Tools MeasureTheory

namespace FiniteMemory.Discussion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

/-- Atoms are exactly the extreme points of the trace-one part of the cone of squares. -/
theorem extreme_state_iff_atom (p : E) :
    p ∈ Set.extremePoints ℝ J.states ↔ J.IsAtom p := by
  have hAtom {x : E} (h : J.IsAtom x) : x ∈ J.states :=
    ⟨⟨x, h.1.symm⟩, J.trace_atom h⟩
  have hConv : J.states = convexHull ℝ {x : E | J.IsAtom x} := by
    apply Set.Subset.antisymm _ (convexHull_min (fun _ h => hAtom h) ?_)
    · intro x hx
      obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
      change x = F.diagonal a at ha
      have hstates : F.diagonal a ∈ J.states := ha ▸ hx
      have hc := (EuclideanJordanData.Frame.diagonal_mem_cone_iff J F a).mp hstates.1
      have hsum : (∑ i, a i) = 1 := by
        have h := hstates.2
        change J.trace (∑ i, a i • F.atom i) = 1 at h
        simpa only [map_sum, map_smul, smul_eq_mul, J.trace_atom (F.isAtom _), mul_one] using h
      rw [ha]
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hc i) hsum
        (fun i _ => subset_convexHull ℝ _ (F.isAtom i))
    · intro x hx y hy a b ha hb hab
      refine ⟨J.cone_convex hx.1 hy.1 ha hb hab, ?_⟩
      rw [map_add, map_smul, map_smul, hx.2, hy.2]
      simpa using hab
  constructor
  · rw [hConv]
    exact fun h => extremePoints_convexHull_subset h
  · intro hp
    refine mem_extremePoints_iff_left.mpr ⟨hAtom hp, ?_⟩
    rintro x hx y hy ⟨a,b,ha,hb,hab,he⟩
    have hunit z : J.traceForm J.unit z = J.trace z :=
      (J.traceForm_comm _ _).trans (J.traceForm_unit z)
    have hcomplement z : J.traceForm (J.unit-p) z = J.trace z - J.traceForm p z := by
      change J.traceBilinForm (J.unit-p) z = _
      simp only [map_sub, LinearMap.sub_apply, EuclideanJordanData.traceBilinForm_apply, hunit]
    have hbound z (hz : z ∈ J.states) : J.traceForm p z ≤ 1 := by
      have h := J.traceForm_idempotent_cone_nonnegative (J.idempotent_complement hp.1) hz.1
      rw [hcomplement, hz.2] at h
      exact sub_nonneg.mp h
    have heq := congrArg (J.traceBilinForm p) he
    simp only [map_add, map_smul, smul_eq_mul, EuclideanJordanData.traceBilinForm_apply] at heq
    have hpp : J.traceForm p p = 1 := by
      rw [EuclideanJordanData.traceForm, hp.1, J.trace_atom hp]
    have hxp : J.traceForm p x = 1 := by
      rw [hpp] at heq
      by_contra! hn
      have hlt := lt_of_le_of_ne (hbound x hx) hn
      nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr (hbound y hy))]
    have hzero : J.traceForm (J.unit-p) x = 0 := by rw [hcomplement, hx.2, hxp, sub_self]
    have hpx := J.cone_zero_pairing_support (J.idempotent_complement hp.1) hx.1 hzero
    rw [map_sub, LinearMap.sub_apply, J.product.unit_left, sub_eq_zero] at hpx
    have hu : J.product.quadraticRepresentation p x = x := by
      have hh : J.product.product p (J.product.product p x) = x :=
        (congrArg (J.product.product p) hpx).symm.trans hpx.symm
      rw [J.product.quadraticRepresentation_apply, hp.1, hh, ← hpx]
      module
    rw [J.atom_compression hp, hxp, one_smul] at hu
    exact hu.symm

/-- The quadratic representation of every interior point is an
order automorphism, via its spectral logarithm. -/
theorem quadraticInterior_orderUnit (c : E) (hc : c ∈ J.interiorCone) :
    ∃ u ∈ J.openConeAutomorphisms, (u : End ℝ E) = J.product.quadraticRepresentation c := by
  obtain ⟨n,F,a,hcF⟩ := J.spectral_resolution c
  change c = F.diagonal a at hcF
  have hpos := (EuclideanJordanData.Frame.diagonal_mem_interiorCone_iff J F a).mp (hcF ▸ hc)
  let b i := Real.log (a i)
  let x := (2 : ℝ) • F.diagonal b
  refine ⟨expEndUnit (J.product.product x), J.exp_multiplication_openConeAutomorphism x, ?_⟩
  rw [coe_expEndUnit, show J.product.product x = (2 : ℝ) • J.product.product (F.diagonal b) from map_smul J.product.product (2 : ℝ) (F.diagonal b),
    F.exp_twice_multiplication_diagonal]
  have hb : (fun i => Real.exp (b i)) = a := funext fun i => Real.exp_log (hpos i)
  rw [hb, hcF]

/-- An interior quadratic letter, with any positive weight, preserves the atom space. -/
theorem weightedQuadratic_pureStep (c : E) (hc : c ∈ J.interiorCone) (r : ℝ) (hr : 0 < r)
    (p : E) (hp : J.IsAtom p) :
    let T := r • J.product.quadraticRepresentation c
    0 < J.trace (T p) ∧ J.IsAtom ((J.trace (T p))⁻¹ • T p) := by
  obtain ⟨u, hu, he⟩ := quadraticInterior_orderUnit J c hc
  have hcone := J.mem_openConeAutomorphisms_iff_cone.mp hu
  have hconeInv := J.mem_openConeAutomorphisms_iff_cone.mp (J.openConeAutomorphisms.inv_mem hu)
  have hscale (a : ℝ) (x : E) (ha : 0 ≤ a) (hx : x ∈ J.cone) : a • x ∈ J.cone :=
    J.product.nonnegative_smul_mem_squareCone x hx a ha
  have htrace (x : E) (hx : x ∈ J.cone) (hn : x ≠ 0) : 0 < J.trace x := by
    obtain ⟨y, rfl⟩ := hx
    exact J.traceForm_self_pos (fun hy => hn (by simp [hy]))
  let T := r • (u : End ℝ E)
  let R := r⁻¹ • (↑u⁻¹ : End ℝ E)
  have hRT : R * T = 1 := by
    unfold R T
    rw [smul_mul_smul, inv_mul_cancel₀ hr.ne', one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hTR : T * R = 1 := by
    unfold R T
    rw [smul_mul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h := normalizedConeUpdate_extreme J.cone J.trace hscale htrace T R
    (fun x hx => hscale r _ hr.le ((hcone x).mpr hx))
    (fun x hx => hscale r⁻¹ _ (inv_nonneg.mpr hr.le) ((hconeInv x).mpr hx))
    hRT hTR p ((extreme_state_iff_atom J p).mpr hp)
  refine ⟨by simpa only [T, he] using h.1, (extreme_state_iff_atom J _).mp ?_⟩
  simpa only [T, he, EuclideanJordanData.states] using h.2

/-- Positive multiples of quadratic maps by interior elements preserve the atom space, and their
outcome probabilities sum to one when the unread sum is trace preserving. -/
theorem weightedQuadratic_emission {A : Type*} [Fintype A] (c : A → E)
    (hc : ∀ a, c a ∈ J.interiorCone) (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (htrace : ∀ x, ∑ a, J.trace ((r a • J.product.quadraticRepresentation (c a)) x) = J.trace x)
    (p : E) (hp : J.IsAtom p) :
    let T (a : A) := r a • J.product.quadraticRepresentation (c a)
    (∀ a, 0 < J.trace (T a p) ∧ J.IsAtom ((J.trace (T a p))⁻¹ • T a p)) ∧
      (∑ a, J.trace (T a p)) = 1 :=
  ⟨fun a => weightedQuadratic_pureStep J (c a) (hc a) (r a) (hr a) p hp,
    (htrace p).trans (J.trace_atom hp)⟩

/-- Word probability along the normalized state updates, conditional on the start state. -/
def trajectoryWord {V A : Type*} [AddCommGroup V] [Module ℝ V]
    (tr : V →ₗ[ℝ] ℝ) (T : A → End ℝ V) : List A → V → ℝ
  | [], _ => 1
  | a :: w, p => tr (T a p) * trajectoryWord tr T w ((tr (T a p))⁻¹ • T a p)

theorem trajectoryWord_eq_wordMap {V A : Type*} [AddCommGroup V] [Module ℝ V]
    (tr : V →ₗ[ℝ] ℝ) (T : A → End ℝ V) (P : V → Prop)
    (hP : ∀ p, P p → tr p = 1)
    (hStep : ∀ a p, P p → 0 < tr (T a p) ∧ P ((tr (T a p))⁻¹ • T a p))
    (w : List A) (p : V) (hp : P p) :
    trajectoryWord tr T w p = tr (wordMap T w p) := by
  induction w generalizing p with
  | nil => exact (hP p hp).symm
  | cons a w ih =>
    let t := tr (T a p)
    have h := hStep a p hp
    change t * trajectoryWord tr T w (t⁻¹ • T a p) = tr (wordMap T w (T a p))
    rw [ih _ h.2, map_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h.1.ne', one_mul]

/-- For positive multiples of quadratic updates by interior elements and an integrable atom
probability measure, the word probabilities equal the unnormalized trace function from its
barycenter. -/
theorem weightedQuadratic_trajectoryLaw {A : Type*} [MeasurableSpace E]
    (c : A → E) (hc : ∀ a, c a ∈ J.interiorCone) (r : A → ℝ) (hr : ∀ a, 0 < r a)
    (μ : Measure {p : E // J.IsAtom p}) [IsProbabilityMeasure μ]
    (hInt : Integrable (Subtype.val : {p : E // J.IsAtom p} → E) μ)
    (ρ : E) (hρ : (∫ p : {p : E // J.IsAtom p}, p.val ∂μ) = ρ) (w : List A) :
    let T (a : A) := r a • J.product.quadraticRepresentation (c a)
    (∫ p : {p : E // J.IsAtom p}, trajectoryWord J.trace T w p.val ∂μ) =
      J.trace (wordMap T w ρ) := by
  let T (a : A) := r a • J.product.quadraticRepresentation (c a)
  let L := (J.trace.comp (wordMap T w)).toContinuousLinearMap
  change (∫ p : {p : E // J.IsAtom p}, trajectoryWord J.trace T w p.val ∂μ) = L ρ
  have he (p : {p : E // J.IsAtom p}) : trajectoryWord J.trace T w p.val = L p.val :=
    trajectoryWord_eq_wordMap J.trace T J.IsAtom (fun _ h => J.trace_atom h)
      (fun a q h => weightedQuadratic_pureStep J (c a) (hc a) (r a) (hr a) q h) _ _ p.property
  simp_rw [he]
  rw [L.integral_comp_comm hInt, hρ]

end FiniteMemory.Discussion
