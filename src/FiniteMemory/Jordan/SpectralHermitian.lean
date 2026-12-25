module

public import FiniteMemory.Jordan.SpectralRepresentation
public import FiniteMemory.Jordan.TraceAdjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! On the whole representation, the compatible Hermitian form makes the
orthogonal complement of the nonzero diagonal ranges invariant. On each irreducible component
some diagonal operator has a nonzero eigenvalue; this rules out the complement. -/

@[expose] public section
noncomputable section

open Module
open scoped InnerProductSpace BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def reducedAdjoint (Z : J.reducedStructureLie) : J.reducedStructureLie :=
  ⟨J.traceAdjoint Z.val, J.traceAdjoint_mem_reducedStructureLie Z.property⟩

/-- Compatibility with the Cartan decomposition: derivations are represented by
skew-adjoint operators and traceless multiplications by self-adjoint ones. -/
def CompatibleHermitian (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) : Prop :=
  ∀ Z, (s Z).adjoint = s (J.reducedAdjoint Z)

theorem compatibleHermitian_iff (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) :
    J.CompatibleHermitian s ↔
    (∀ (D : End ℝ E) (hD : J.IsDerivation D),
      (s ⟨D, J.derivation_mem_reducedStructureLie hD⟩).adjoint =
        -s ⟨D, J.derivation_mem_reducedStructureLie hD⟩) ∧
    (∀ (x : E) (hx : J.trace x = 0),
      (s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩).adjoint =
        s ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩) := by
  constructor
  · intro hs
    constructor
    · intro D hD
      rw [hs, show J.reducedAdjoint ⟨D, J.derivation_mem_reducedStructureLie hD⟩ =
        -⟨D, J.derivation_mem_reducedStructureLie hD⟩ from Subtype.ext (J.traceAdjoint_derivation hD), map_neg]
    · intro x hx
      rw [hs, show J.reducedAdjoint ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ =
        ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩ from
        Subtype.ext (J.traceAdjoint_multiplication x)]
  · rintro ⟨hDa, hLa⟩ Z
    obtain ⟨D, x, hD, hx, hZ⟩ := J.mem_reducedStructureLie.mp Z.property
    let D0 : J.reducedStructureLie := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
    let L0 : J.reducedStructureLie := ⟨J.product.product x, J.multiplication_mem_reducedStructureLie hx⟩
    have he : Z = D0 + L0 := Subtype.ext hZ
    have ha : J.reducedAdjoint Z = -D0 + L0 := by
      apply Subtype.ext
      change J.traceAdjoint Z.val = -D + J.product.product x
      rw [hZ, J.traceAdjoint_add, J.traceAdjoint_derivation hD, J.traceAdjoint_multiplication]
    rw [ha, he]
    simp only [map_add, map_neg]
    exact congrArg₂ (· + ·) (hDa D hD) (hLa x hx)

def InvariantComplexSubspace (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V)
    (W : Submodule ℂ V) : Prop :=
  ∀ Z, Set.MapsTo (s Z) W W

namespace Frame

variable {J} {n : ℕ} (F : J.Frame n)

/-- The spectral nontriviality premise is imposed on each irreducible invariant
complex subspace. A finite-dimensional subspace expresses irreducibility by
having no proper nonzero invariant complex subspace. -/
def DiagonalAttainmentOnIrreducibles (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) : Prop :=
  ∀ W : Submodule ℂ V, W ≠ ⊥ → J.InvariantComplexSubspace s W →
    (∀ W' : Submodule ℂ V, W' ≤ W → J.InvariantComplexSubspace s W' → W' = ⊥ ∨ W' = W) →
      ∃ (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (μ : ℂ) (v : V),
        v ∈ W ∧ v ≠ 0 ∧ μ ≠ 0 ∧ s (F.diagonalElement a ha) v = μ • v

private theorem nonzeroWeight_orthogonal_invariant (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) : J.InvariantComplexSubspace s (F.nonzeroWeightSubmodule s)ᗮ := by
  intro Z v hv
  let N := F.nonzeroWeightSubmodule s
  apply (N.mem_orthogonal _).mpr
  intro u hu
  rw [← LinearMap.adjoint_inner_left, hc Z]
  exact (N.mem_orthogonal v).mp hv _ (F.mapsTo_nonzeroWeightSubmodule hJ s hs _ hu)

private theorem diagonalAction_eq_zero_of_mem_orthogonal
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (p : Fin n) {v : V}
    (hv : v ∈ (F.nonzeroWeightSubmodule s)ᗮ) : s (F.diagonalElement a ha) v = 0 := by
  let T := s (F.diagonalElement a ha)
  have hstar : T.adjoint = T := by
    have h := hc (F.diagonalElement a ha)
    rw [show J.reducedAdjoint (F.diagonalElement a ha) = F.diagonalElement a ha from by
      apply Subtype.ext
      change J.traceAdjoint ((2 : ℝ) • J.product.product (F.diagonal a)) =
        (2 : ℝ) • J.product.product (F.diagonal a)
      rw [J.traceAdjoint_smul, J.traceAdjoint_multiplication]] at h
    exact h
  have h := ((F.nonzeroWeightSubmodule s).mem_orthogonal v).mp hv (T (T v))
    (F.diagonalAction_mem_nonzeroWeightSubmodule s a ha p (T v))
  rw [← LinearMap.adjoint_inner_right, hstar] at h
  exact inner_self_eq_zero.mp h

theorem nonzeroWeightSubmodule_eq_top_of_irreducible_attainment (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) (he : F.DiagonalAttainmentOnIrreducibles s) :
    F.nonzeroWeightSubmodule s = ⊤ := by
  classical
  let N := F.nonzeroWeightSubmodule s
  have hbot : Nᗮ = ⊥ := by
    by_contra hb
    let p (d : ℕ) : Prop := ∃ W : Submodule ℂ V, W ≤ Nᗮ ∧ W ≠ ⊥ ∧
      J.InvariantComplexSubspace s W ∧ finrank ℂ W = d
    have he' : ∃ d, p d := ⟨_, Nᗮ, le_rfl, hb, F.nonzeroWeight_orthogonal_invariant hJ s hs hc, rfl⟩
    obtain ⟨W, hW, hW0, hWi, hd⟩ := Nat.find_spec he'
    have hirr (W' : Submodule ℂ V) (hle : W' ≤ W) (hWi' : J.InvariantComplexSubspace s W') :
        W' = ⊥ ∨ W' = W := by
      by_cases hW' : W' = ⊥
      · exact Or.inl hW'
      right
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [hd]
      exact Nat.find_min' he' ⟨W', hle.trans hW, hW', hWi', rfl⟩
    obtain ⟨a, ha, μ, v, hv, hv0, hμ, hdiag⟩ := he W hW0 hWi hirr
    rw [F.diagonalAction_eq_zero_of_mem_orthogonal s hc a ha ⟨0, hn⟩ (hW hv)] at hdiag
    exact hv0 ((smul_eq_zero.mp hdiag.symm).resolve_left hμ)
  have h := (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := N))
  rwa [hbot, sup_bot_eq] at h

theorem frame_projectors_mul_of_irreducible_attainment (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) (he : F.DiagonalAttainmentOnIrreducibles s) (i j : Fin n) :
    J.representationCandidate hJ s (F.atom i) * J.representationCandidate hJ s (F.atom j) =
      if i = j then J.representationCandidate hJ s (F.atom i) else 0 := by
  ext v
  have hv : v ∈ F.nonzeroWeightSubmodule s :=
    (F.nonzeroWeightSubmodule_eq_top_of_irreducible_attainment hn hJ s hs hc he).symm ▸ Submodule.mem_top
  have h := F.projectors_mul_on_nonzeroWeightSubmodule hn hJ s hs i j v hv
  by_cases hij : i = j <;> simpa only [mul_apply_eq_comp, hij, ite_true, ite_false,
    LinearMap.zero_apply] using h

theorem representationCandidate_preserves_of_irreducible_attainment (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) (he : F.DiagonalAttainmentOnIrreducibles s) :
    J.PreservesJordanProduct (J.representationCandidate hJ s) :=
  EuclideanJordanData.Frame.representationCandidate_preserves J F hJ s
    (F.frame_projectors_mul_of_irreducible_attainment hn hJ s hs hc he)

end Frame

theorem representationCandidate_symmetric (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s) (x : E) :
    (J.representationCandidate hJ s x).IsSymmetric := by
  rw [J.representationCandidate_apply]
  apply LinearMap.IsSymmetric.add
  · change (((2 : ℝ) : ℂ) • s (J.centeredMultiplication hJ x)).IsSymmetric
    apply LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
    apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
    change (s (J.centeredMultiplication hJ x)).adjoint = s (J.centeredMultiplication hJ x)
    rw [hc]
    congr 1
    exact Subtype.ext (J.traceAdjoint_multiplication (J.traceZeroPart x))
  · change ((J.unitCoefficient x : ℂ) • (1 : End ℂ V)).IsSymmetric
    exact LinearMap.IsSymmetric.one.smul (Complex.conj_ofReal _)

theorem representationCandidate_positive_of_mem_cone (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s)) {x : E}
    (hx : x ∈ J.cone) : (J.representationCandidate hJ s x).IsPositive := by
  obtain ⟨y, rfl⟩ := hx
  let A := J.representationCandidate hJ s y
  have hA := (LinearMap.isSymmetric_iff_isSelfAdjoint A).mp (J.representationCandidate_symmetric hJ s hc y)
  have hstar : A.adjoint = A := hA
  rw [hp]
  change ((1 / 2 : ℝ) • (A * A + A * A)).IsPositive
  rw [show ((1 / 2 : ℝ) • (A * A + A * A)) = A * A by module]
  rw [show A * A = A * A.adjoint by rw [hstar]]
  exact LinearMap.isPositive_self_comp_adjoint A

theorem representationCandidate_covariance (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s))
    (Z : J.reducedStructureLie) (x : E) :
    J.representationCandidate hJ s (Z.val x) =
      s Z * J.representationCandidate hJ s x + J.representationCandidate hJ s x * (s Z).adjoint := by
  obtain ⟨D, y, hD, hy, hZ⟩ := J.mem_reducedStructureLie.mp Z.property
  let D0 : J.reducedStructureLie := ⟨D, J.derivation_mem_reducedStructureLie hD⟩
  let L0 : J.reducedStructureLie := ⟨J.product.product y, J.multiplication_mem_reducedStructureLie hy⟩
  let φ := J.representationCandidate hJ s
  have hcd := (J.compatibleHermitian_iff s).mp hc
  have hDstar : (s D0).adjoint = -s D0 := hcd.1 D hD
  have hLstar : (s L0).adjoint = s L0 := hcd.2 y hy
  have hDe : φ (D x) = s D0 * φ x - φ x * s D0 := by
    exact (J.representationCandidate_derivation_covariant hJ s hD x).symm
  have hLe : φ (J.product.product y x) = s L0 * φ x + φ x * s L0 := by
    rw [hp, J.representationCandidate_traceless hJ s hy]
    change (1 / 2 : ℝ) • (((2 : ℝ) • s L0) * φ x + φ x * ((2 : ℝ) • s L0)) = _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    module
  have hZ' : Z = D0 + L0 := Subtype.ext hZ
  have hex : Z.val x = D x + J.product.product y x := LinearMap.congr_fun hZ x
  change φ (Z.val x) = s Z * φ x + φ x * (s Z).adjoint
  rw [hex, map_add, hDe, hLe, hZ']
  simp only [map_add, hDstar, hLstar, add_mul, mul_add, mul_neg]
  abel

namespace Frame

variable {J} {n : ℕ} (F : J.Frame n)

def diagonalWeightSpace (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (i : Fin n) : Submodule ℂ V :=
  ⨅ a : {a : Fin n → ℝ // ∑ j, a j = 0}, (s (F.diagonalElement a.val a.property)).eigenspace (a.val i)

theorem representationCandidate_frameProjection_of_jordan (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s)) (i : Fin n) :
    (J.representationCandidate hJ s (F.atom i)).IsSymmetricProjection ∧
      (J.representationCandidate hJ s (F.atom i)).range = F.diagonalWeightSpace s i := by
  let P (j : Fin n) := J.representationCandidate hJ s (F.atom j)
  have hPi (j : Fin n) : IsIdempotentElem (P j) := by
    have h := hp (F.atom j) (F.atom j)
    rw [(F.isAtom j).1] at h
    change P j = (1 / 2 : ℝ) • (P j * P j + P j * P j) at h
    change P j * P j = P j
    linear_combination (norm := module) -h
  have hP (j : Fin n) : P j * P i = if j = i then P j else 0 := by
    by_cases hji : j = i
    · subst j
      simpa only [ite_true] using show P i * P i = P i from hPi i
    · have h := hp (F.atom j) (F.atom i)
      rw [F.orthogonal j i hji, map_zero] at h
      change 0 = (1 / 2 : ℝ) • (P j * P i + P i * P j) at h
      have hh := (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have hId : P j * P j = P j := hPi j
      have hLeft : P j * (P j * P i) = P j * P i := by rw [← mul_assoc, hId]
      have hRight : P j * (P i * P j) = (P j * P i) * P j := (mul_assoc _ _ _).symm
      have hDouble : (2 : ℝ) • ((P j * P i) * P j) = 0 := by
        have hSandwich := congrArg (fun A : End ℂ V => P j * A * P j) hh
        rw [mul_add, hLeft, hRight, add_mul, mul_assoc (P j * P i), hId, mul_zero, zero_mul] at hSandwich
        rw [two_smul]
        exact hSandwich
      have hz := (smul_eq_zero.mp hDouble).resolve_left two_ne_zero
      have hprod := congrArg (fun A : End ℂ V => P j * A) hh
      rw [mul_add, hLeft, hRight, hz, add_zero, mul_zero] at hprod
      simpa only [hji, ite_false] using hprod
  have hfix (v : V) : v ∈ (P i).range ↔ P i v = v := by
    constructor
    · rintro ⟨w, rfl⟩
      have hh := LinearMap.congr_fun (hP i) w
      simpa only [ite_true, mul_apply_eq_comp] using hh
    · exact fun h => ⟨v, h⟩
  refine ⟨⟨?_, J.representationCandidate_symmetric hJ s hc (F.atom i)⟩, ?_⟩
  · change P i * P i = P i
    simpa only [ite_true] using hP i
  ext v
  simp only [diagonalWeightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff]
  constructor
  · rintro ⟨w, rfl⟩ a
    rw [F.representationCandidate_diagonalElement hJ s a.val a.property]
    have hEval (j : Fin n) : P j (P i w) = if j = i then P i w else 0 := by
      have hh := LinearMap.congr_fun (hP j) w
      by_cases hji : j = i
      · subst j
        simpa only [mul_apply_eq_comp, ite_true] using hh
      · simpa only [mul_apply_eq_comp, hji, ite_false, LinearMap.zero_apply] using hh
    change (∑ j, (a.val j) • P j) (P i w) = (a.val i : ℝ) • P i w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hEval, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro h
    apply (hfix v).mpr
    let a (j : Fin n) : ℝ := (if j = i then (n : ℝ) else 0) - 1
    have ha : ∑ j, a j = 0 := by
      simp [a, Finset.sum_sub_distrib]
    have hd : s (F.diagonalElement a ha) = (n : ℝ) • P i - 1 := by
      rw [F.representationCandidate_diagonalElement hJ s a ha]
      simp only [a, sub_smul, ite_smul, zero_smul, one_smul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, P, F.representationCandidate_atoms_sum hJ s]
    have hh := h ⟨a, ha⟩
    change s (F.diagonalElement a ha) v = (a i : ℝ) • v at hh
    rw [hd, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hh
    simp only [a, ite_true] at hh
    have hnz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply smul_right_injective V hnz
    linear_combination (norm := module) hh

theorem diagonalWeightSpace_iSup_eq_top_of_jordan (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hc : J.CompatibleHermitian s)
    (hp : J.PreservesJordanProduct (J.representationCandidate hJ s)) :
    (⨆ i, F.diagonalWeightSpace s i) = ⊤ := by
  let W := ⨆ i, F.diagonalWeightSpace s i
  apply top_unique
  intro v _
  have hh := LinearMap.congr_fun (F.representationCandidate_atoms_sum hJ s) v
  rw [one_apply_eq_self, LinearMap.sum_apply] at hh
  rw [← hh]
  exact W.sum_mem fun i _ => (le_iSup (fun i => F.diagonalWeightSpace s i) i)
    ((F.representationCandidate_frameProjection_of_jordan hn hJ s hc hp i).2 ▸
      LinearMap.mem_range_self _ v)

theorem representationCandidate_frameProjection (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) (he : F.DiagonalAttainmentOnIrreducibles s) (i : Fin n) :
    (J.representationCandidate hJ s (F.atom i)).IsSymmetricProjection ∧
      (J.representationCandidate hJ s (F.atom i)).range = F.diagonalWeightSpace s i :=
  F.representationCandidate_frameProjection_of_jordan hn hJ s hc
    (F.representationCandidate_preserves_of_irreducible_attainment hn hJ s hs hc he) i

theorem diagonalWeightSpace_iSup_eq_top (hn : 0 < n) (hJ : J.IsSimple)
    (s : J.reducedStructureLie →ₗ⁅ℝ⁆ End ℂ V) (hs : F.SpectralUpperBound s)
    (hc : J.CompatibleHermitian s) (he : F.DiagonalAttainmentOnIrreducibles s) :
    (⨆ i, F.diagonalWeightSpace s i) = ⊤ :=
  F.diagonalWeightSpace_iSup_eq_top_of_jordan hn hJ s hc
    (F.representationCandidate_preserves_of_irreducible_attainment hn hJ s hs hc he)

end Frame

end FiniteMemory.Jordan.EuclideanJordanData
