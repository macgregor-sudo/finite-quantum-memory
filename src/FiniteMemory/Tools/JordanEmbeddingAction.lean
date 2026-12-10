/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.SpectralHermitian
public import FiniteMemory.Jordan.StructureSemisimple
public import FiniteMemory.Tools.LieSection
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

namespace FiniteMemory.Jordan.EuclideanJordanData

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {J : EuclideanJordanData E}

private noncomputable def congruenceAction (Y X : End ℂ V) : End ℂ V := Y * X + X * star Y

private theorem congruenceAction_lie (Y Z X : End ℂ V) :
    congruenceAction ⁅Y, Z⁆ X =
      congruenceAction Y (congruenceAction Z X) - congruenceAction Z (congruenceAction Y X) := by
  simp only [congruenceAction, Ring.lie_def, star_sub, star_mul]
  noncomm_ring

private noncomputable def infinitesimalEmbeddingGraph (φ : E →ₗ[ℝ] End ℂ V) :
    LieSubalgebra ℝ (End ℂ V × End ℝ E) where
  carrier := {a | ∀ x, φ (a.2 x) = congruenceAction a.1 (φ x)}
  zero_mem' := by intro x; simp [congruenceAction]
  add_mem' {p q} hp hq := by
    intro x
    change φ (p.2 x + q.2 x) = congruenceAction (p.1 + q.1) (φ x)
    simp only [map_add, hp x, hq x, congruenceAction, add_mul, mul_add, star_add]
    abel
  smul_mem' t p hp := by
    intro x
    change φ (t • p.2 x) = congruenceAction (t • p.1) (φ x)
    simp only [map_smul, hp x, congruenceAction, star_smul, star_trivial, smul_mul_assoc,
      mul_smul_comm, smul_add]
  lie_mem' {p q} hp hq := by
    intro x
    change φ (p.2 (q.2 x) - q.2 (p.2 x)) = congruenceAction ⁅p.1, q.1⁆ (φ x)
    rw [map_sub, hp (q.2 x), hq (p.2 x), hp x, hq x, congruenceAction_lie]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_embeddingLieLift (hJ : J.IsSimple) (φ : E →ₗ[ℝ] End ℂ V)
    (hφ : J.PreservesJordanProduct φ) (hHerm : ∀ x, star (φ x) = φ x) :
    ∃ s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V,
      (∀ Z, LinearMap.trace ℂ V (s Z) = 0) ∧
        ∀ Z x, φ (Z.val x) = congruenceAction (s Z) (φ x) := by
  let P := infinitesimalEmbeddingGraph φ
  let π := LieHom.snd ℝ (End ℂ V) (End ℝ E)
  let M := P.map π
  have hL (x : E) : ((1 / 2 : ℝ) • φ x, J.product.product x) ∈ P := by
    intro y
    change φ (J.product.product x y) = congruenceAction ((1 / 2 : ℝ) • φ x) (φ y)
    rw [hφ, congruenceAction]
    simp only [star_smul, star_trivial, hHerm, smul_mul_assoc, mul_smul_comm, smul_add]
  have hM (x : E) : J.product.product x ∈ M := ⟨_, hL x, rfl⟩
  have hDer : J.derivations ≤ M := J.derivations_le_of_contains_inner hJ M
    (fun x y => M.lie_mem (hM x) (hM y))
  let Q := P.comap ((LieHom.id : End ℂ V →ₗ⁅ℝ⁆ End ℂ V).prodMap J.reducedStructureLie.incl)
  let q := (LieHom.snd ℝ (End ℂ V) J.reducedStructureLie).comp Q.incl
  have hq : Function.Surjective q := by
    intro Z
    obtain ⟨D, x, hD, _, hy⟩ := J.mem_reducedStructureLie.mp Z.property
    have hZ : Z.val ∈ M := hy.symm ▸ M.add_mem (hDer hD) (hM x)
    obtain ⟨⟨Y, B⟩, hB, he⟩ := hZ
    refine ⟨⟨(Y, Z), ?_⟩, rfl⟩
    change (Y, Z.val) ∈ P
    change B = Z.val at he
    rwa [← he]
  let : HasTrivialRadical ℝ J.reducedStructureLie := J.reducedStructure_hasTrivialRadical hJ
  obtain ⟨u, hu⟩ := FiniteMemory.exists_lieSection_of_surjective_semisimple q hq
  let s := (LieHom.fst ℝ (End ℂ V) J.reducedStructureLie).comp (Q.incl.comp u)
  let τ : End ℂ V →ₗ⁅ℝ⁆ ℂ :=
    { toLinearMap := (LinearMap.trace ℂ V).restrictScalars ℝ
      map_lie' := by
        intro X Y
        change LinearMap.trace ℂ V ⁅X,Y⁆ = _ * _ - _ * _
        rw [LinearMap.trace_lie, mul_comm, sub_self] }
  have hτ : τ.comp s = 0 := FiniteMemory.lieHom_eq_zero_of_isAbelian_image _ (by
    intro X Y
    change _ * _ - _ * _ = (0 : ℂ)
    rw [mul_comm, sub_self])
  refine ⟨s, fun Z => congrArg (fun t : J.reducedStructureLie →ₗ⁅ℝ⁆ ℂ => t Z) hτ, ?_⟩
  intro Z x
  have hZ : (u Z).val.2 = Z := congrArg (fun t : J.reducedStructureLie →ₗ⁅ℝ⁆
    J.reducedStructureLie => t Z) hu
  have h := (u Z).property
  change ∀ y, φ ((u Z).val.2.val y) = congruenceAction (s Z) (φ y) at h
  rw [hZ] at h
  exact h x

private theorem trace_star_end (Y : End ℂ V) :
    LinearMap.trace ℂ V (star Y) = star (LinearMap.trace ℂ V Y) := by
  let b := stdOrthonormalBasis ℂ V
  let M := LinearMap.toMatrixOrthonormal b
  simp only [LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  change (M (star Y)).trace = star (M Y).trace
  rw [map_star]
  exact Matrix.trace_conjTranspose _

omit [FiniteDimensional ℝ E] in
private theorem eq_smul_one_of_commutes_with_embedding [Nontrivial V]
    (φ : E →ₗ[ℝ] End ℂ V)
    (hIrr : ∀ W : Submodule ℂ V, (∀ x, Set.MapsTo (φ x) W W) → W = ⊥ ∨ W = ⊤)
    (Y : End ℂ V) (hY : ∀ x, Commute Y (φ x)) : ∃ c : ℂ, Y = c • 1 := by
  obtain ⟨c, hc⟩ := Y.exists_eigenvalue
  have hW (x : E) : Set.MapsTo (φ x) (Y.eigenspace c) (Y.eigenspace c) := by
    intro v hv
    change v ∈ Y.eigenspace c at hv
    change φ x v ∈ Y.eigenspace c
    rw [End.mem_eigenspace_iff] at hv ⊢
    have he := LinearMap.congr_fun (hY x).eq v
    change Y (φ x v) = φ x (Y v) at he
    rw [he, hv, map_smul]
  have ht : Y.eigenspace c = ⊤ := (hIrr _ hW).resolve_left hc
  exact ⟨c, LinearMap.ext fun v => End.mem_eigenspace_iff.mp (ht.symm ▸ Submodule.mem_top)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- A unital Hermitian Jordan embedding acting irreducibly on its carrier determines
a compatible trace-zero Lie action. Its normalization on the traceless multiplications
recovers the given Jordan embedding. -/
theorem exists_compatibleAction_of_irreducibleEmbedding [Nontrivial V] (hJ : J.IsSimple)
    (φ : E →ₗ[ℝ] End ℂ V) (hφ : J.PreservesJordanProduct φ) (hUnit : φ J.unit = 1)
    (hHerm : ∀ x, star (φ x) = φ x)
    (hIrr : ∀ W : Submodule ℂ V, (∀ x, Set.MapsTo (φ x) W W) → W = ⊥ ∨ W = ⊤) :
    ∃ s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V,
      (∀ Z, LinearMap.trace ℂ V (s Z) = 0) ∧ J.CompatibleHermitian s ∧
        J.representationCandidate hJ s = φ ∧
        (∀ x (hx : J.trace x = 0),
          s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ = (1 / 2 : ℝ) • φ x) ∧
        ∀ Z x, φ (Z.val x) = s Z * φ x + φ x * star (s Z) ∧
          φ (J.traceAdjoint Z.val x) = star (s Z) * φ x + φ x * s Z := by
  obtain ⟨s, htrace, hcov⟩ := exists_embeddingLieLift hJ φ hφ hHerm
  have hmul (x : E) (hx : J.trace x = 0) :
      s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ = (1 / 2 : ℝ) • φ x := by
    let B := s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩
    let X := (1 / 2 : ℝ) • φ x
    let Y := B - X
    have hX (z : E) : φ (J.product.product x z) = congruenceAction X (φ z) := by
      rw [hφ, congruenceAction]
      simp only [X, star_smul, star_trivial, hHerm, smul_mul_assoc, mul_smul_comm, smul_add]
    have hY (z : E) : congruenceAction Y (φ z) = 0 := by
      have he : congruenceAction B (φ z) = congruenceAction X (φ z) :=
        (hcov ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ z).symm.trans (hX z)
      simpa only [Y, congruenceAction, sub_mul, mul_sub, star_sub, sub_add_sub_comm] using sub_eq_zero.mpr he
    have hstar : star Y = -Y := by
      simpa [hUnit, congruenceAction, eq_neg_iff_add_eq_zero, add_comm] using hY J.unit
    have hComm (z : E) : Commute Y (φ z) := by
      apply sub_eq_zero.mp
      simpa [congruenceAction, hstar, sub_eq_add_neg] using hY z
    obtain ⟨c, he⟩ := eq_smul_one_of_commutes_with_embedding φ hIrr Y hComm
    have hRe : (LinearMap.trace ℂ V Y).re = 0 := by
      have h := trace_star_end Y
      rw [hstar, map_neg] at h
      have hr := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hr
      linarith
    have hIm : (LinearMap.trace ℂ V Y).im = 0 := by
      have h := trace_star_end (φ x)
      rw [hHerm] at h
      have hi := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at hi
      change (LinearMap.trace ℂ V (B - X)).im = 0
      rw [map_sub, show LinearMap.trace ℂ V B = 0 from htrace _, zero_sub]
      have hz : (LinearMap.trace ℂ V (φ x)).im = 0 := by linarith
      have ht : LinearMap.trace ℂ V X = (1 / 2 : ℝ) • LinearMap.trace ℂ V (φ x) :=
        ((LinearMap.trace ℂ V).restrictScalars ℝ).map_smul _ _
      rw [ht, Complex.neg_im, Complex.smul_im, hz, smul_zero, neg_zero]
    have ht : LinearMap.trace ℂ V Y = 0 := Complex.ext hRe hIm
    rw [he, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
    have hc : c = 0 := (mul_eq_zero.mp ht).resolve_right (by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne')
    have hzero : Y = 0 := by simpa [hc] using he
    exact sub_eq_zero.mp hzero
  have hCompat : J.CompatibleHermitian s := by
    apply (J.compatibleHermitian_iff s).mpr
    constructor
    · intro D hD
      have h := hcov ⟨D, J.derivation_mem_reducedStructureLie hD⟩ J.unit
      change φ (D J.unit) = congruenceAction _ (φ J.unit) at h
      rw [J.derivation_unit hD, map_zero, hUnit] at h
      change star (s _) = -s _
      simpa [congruenceAction, eq_neg_iff_add_eq_zero, add_comm] using h.symm
    · intro x hx
      rw [hmul x hx]
      change star ((1 / 2 : ℝ) • φ x) = _
      rw [star_smul, star_trivial, hHerm]
  refine ⟨s, htrace, hCompat, ?_, hmul, fun Z x => ⟨hcov Z x, ?_⟩⟩
  · apply LinearMap.ext
    intro x
    have h := hmul (J.traceZeroPart x) (J.trace_traceZeroPart hJ x)
    change s (J.centeredMultiplication hJ x) = _ at h
    rw [J.representationCandidate_apply, h, J.traceZeroPart_apply, map_sub, map_smul, hUnit]
    module
  · have h := hcov (J.reducedAdjoint Z) x
    have ha := hCompat Z
    change star (s Z) = s (J.reducedAdjoint Z) at ha
    rw [← ha, congruenceAction, star_star] at h
    exact h

end FiniteMemory.Jordan.EuclideanJordanData
