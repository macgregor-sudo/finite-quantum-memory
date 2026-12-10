module

public import FiniteMemory.Amplitudes.ConeCompression
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools Module Filter
open scoped NNReal Topology
namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
local notation "L" => J.product.product

/-- The span of the positive part of an invariant cone is a Jordan ideal. -/
theorem span_invariantCone_inter_isIdeal (hJ : J.IsSimple) (C : Submodule ℝ≥0 E)
    (inv : ∀ g ∈ J.coneGroup, ∀ x ∈ C, g.val x ∈ C) :
    J.product.IsJordanIdeal (Submodule.span ℝ ((C : Set E) ∩ J.cone)) := by
  let I := Submodule.span ℝ ((C : Set E) ∩ J.cone)
  intro x hx a
  have hmap (t : ℝ) : I ≤ I.comap (expEnd (t • L a)) := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    change expEnd (t • L a) z ∈ I
    rw [← map_smul]
    exact Submodule.subset_span ⟨J.exp_mul_mem_invariantCone hJ C inv _ hz.1,
      J.exp_multiplication_mem_cone _ hz.2⟩
  have hline (t : ℝ) : expEnd (t • L a) x ∈ I := hmap t hx
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let e := End.toContinuousLinearMap (𝕜 := ℝ) E
  let A := e (L a)
  have hF : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using hasDerivAt_exp_smul_const A (0 : ℝ)
  have hh : HasDerivAt (fun t : ℝ => expEnd (t • L a) x) (L a x) 0 := by
    have hv := hF.clm_apply (hasDerivAt_const (0 : ℝ) x)
    change HasDerivAt (fun t : ℝ => (NormedSpace.exp (e (t • L a))) x) (A x) 0
    simpa only [map_smul, map_zero, add_zero] using hv
  apply I.isClosed_of_finiteDimensional.mem_of_tendsto hh.tendsto_slope
  exact Eventually.of_forall fun t => by
    rw [slope_def_module]
    exact I.smul_mem _ (I.sub_mem (hline t) (hline 0))

private theorem atom_pairing_nonzero_on_spanning {c : E} (hc : J.IsAtom c)
    {S : Set E} (hS : Submodule.span ℝ S = ⊤) : ∃ x ∈ S, J.traceForm c x ≠ 0 := by
  by_contra! h
  have hle : Submodule.span ℝ S ≤ (J.traceBilinForm c).ker :=
    Submodule.span_le.mpr (fun x hx => h x hx)
  have hm : c ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
  have hzero : J.traceForm c c = 0 := hle hm
  exact (J.traceForm_self_pos hc.2.1).ne' hzero

omit [FiniteDimensional ℝ E] in
private theorem mem_of_pos_smul (C : Submodule ℝ≥0 E) {a : ℝ} (ha : 0 < a)
    {x : E} (h : a • x ∈ C) : x ∈ C := by
  have hc := C.smul_mem (⟨a⁻¹, (inv_pos.mpr ha).le⟩ : ℝ≥0) h
  change a⁻¹ • a • x ∈ C at hc
  simpa [smul_smul, ha.ne'] using hc

private theorem cone_eq_of_atom_mem (hJ : J.IsSimple) (C : Submodule ℝ≥0 E)
    (closed : IsClosed (C : Set E)) (inv : ∀ g ∈ J.coneGroup, ∀ x ∈ C, g.val x ∈ C)
    (pointed : ∀ x ∈ C, -x ∈ C → x = 0) {c : E} (hc : J.IsAtom c) (hcC : c ∈ C) :
    (C : Set E) = J.cone := by
  have hspan : Submodule.span ℝ ((C : Set E) ∩ J.cone) = ⊤ := by
    apply (hJ.2 _ (J.span_invariantCone_inter_isIdeal hJ C inv)).resolve_left
    intro he
    apply hc.2.1
    have h : c ∈ Submodule.span ℝ ((C : Set E) ∩ J.cone) :=
      Submodule.subset_span ⟨hcC, ⟨c,hc.1.symm⟩⟩
    rwa [he] at h
  have atoms {p : E} (hp : J.IsAtom p) : p ∈ C := by
    obtain ⟨y, hy, hpy⟩ := J.atom_pairing_nonzero_on_spanning hp hspan
    have hcomp := J.quadratic_mem_invariantCone hJ C closed inv (a := p) ⟨p,hp.1.symm⟩ hy.1
    rw [J.atom_compression hp] at hcomp
    exact mem_of_pos_smul C (lt_of_le_of_ne (J.traceForm_idempotent_cone_nonnegative hp.1 hy.2) hpy.symm) hcomp
  ext x
  obtain ⟨n,F,a,h⟩ := J.spectral_resolution x
  change x = F.diagonal a at h
  rw [h, Frame.diagonal_mem_cone_iff]
  constructor
  · intro hx i
    by_contra! hneg
    have hp := F.isAtom i
    have he := J.quadratic_mem_invariantCone hJ C closed inv (a := F.atom i) ⟨_,hp.1.symm⟩ hx
    rw [J.atom_compression hp, Frame.traceForm_atom_diagonal] at he
    have hh : (-a i) • (-(F.atom i)) ∈ C := by simpa using he
    exact hp.2.1 (pointed _ (atoms hp) (mem_of_pos_smul C (neg_pos.mpr hneg) hh))
  · intro ha
    apply C.sum_mem
    exact fun i _ => C.smul_mem ⟨_,ha i⟩ (atoms (F.isAtom i))

/-- Every closed, pointed, spanning cone invariant under the group `G` (the identity
component of the determinant-one cone automorphisms) of a simple EJA
is the cone of squares or its negative. -/
theorem invariantCone_eq_cone_or_neg (hJ : J.IsSimple) (C : Submodule ℝ≥0 E)
    (closed : IsClosed (C : Set E)) (inv : ∀ g ∈ J.coneGroup, ∀ x ∈ C, g.val x ∈ C)
    (pointed : ∀ x ∈ C, -x ∈ C → x = 0) (spans : Submodule.span ℝ (C : Set E) = ⊤) :
    (C : Set E) = J.cone ∨ (C : Set E) = {x | -x ∈ J.cone} := by
  obtain ⟨n, ⟨F⟩⟩ := J.exists_frame
  let c := F.atom ⟨0, Frame.size_pos_of_nonzero_unit J F hJ.1⟩
  have hc : J.IsAtom c := F.isAtom _
  obtain ⟨x, hx, hcx⟩ := J.atom_pairing_nonzero_on_spanning hc spans
  have he := J.quadratic_mem_invariantCone hJ C closed inv (a := c) ⟨c, hc.1.symm⟩ hx
  rw [J.atom_compression hc] at he
  rcases lt_or_gt_of_ne hcx with hneg | hpos
  · right
    let D := C.comap (-LinearMap.id : E →ₗ[ℝ≥0] E)
    have hc' : c ∈ D := by
      change -c ∈ C
      apply mem_of_pos_smul C (neg_pos.mpr hneg)
      simpa using he
    have hD : (D : Set E) = J.cone := J.cone_eq_of_atom_mem hJ D
      (closed.preimage continuous_neg) (fun g hg y hy => by
        change -(g.val y) ∈ C
        rw [← map_neg]
        exact inv g hg _ hy)
      (fun y hy hny => by
        have h := pointed (-y) hy hny
        exact neg_eq_zero.mp h) hc hc'
    ext y
    change y ∈ C ↔ -y ∈ J.cone
    rw [← hD]
    change y ∈ C ↔ - -y ∈ C
    rw [neg_neg]
  · exact Or.inl (J.cone_eq_of_atom_mem hJ C closed inv pointed hc (mem_of_pos_smul C hpos he))

end FiniteMemory.Jordan.EuclideanJordanData
