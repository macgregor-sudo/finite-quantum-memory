/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.BlockQuotient
public import FiniteMemory.Corner.QuotientCone
public import FiniteMemory.CStar.MatrixOrder

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d k r : ℕ} {n : Fin r → ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}

def inheritedRangeMatrix {S : Submodule ℂ (ComplexMatrix d)} (X : Matrix (Fin k) (Fin k) S) :
    AlbertSequential.AncillaMatrix k d :=
  fun i j => ((X i.1 j.1 : S) : ComplexMatrix d) i.2 j.2

def blockMatrix (Y : Matrix (Fin k) (Fin k) (∀ i, ComplexMatrix (n i))) (i : Fin r) :
    AlbertSequential.AncillaMatrix k (n i) :=
  fun a b => Y a.1 b.1 i a.2 b.2

def IsBlockCP (F : (∀ i, ComplexMatrix (n i)) → (∀ i, ComplexMatrix (n i))) : Prop :=
  ∀ k (Y : Matrix (Fin k) (Fin k) (∀ i, ComplexMatrix (n i))),
    (∀ i, (blockMatrix Y i).PosSemidef) → ∀ i, (blockMatrix (Y.map F) i).PosSemidef

namespace BlockCorner

variable (C : BlockCorner U hU hUU)

theorem theta_amplification_pos_iff (X : Matrix (Fin k) (Fin k) U.toLinearMap.range) :
    (inheritedRangeMatrix X).PosSemidef ↔ ∀ i, (blockMatrix (X.map C.theta) i).PosSemidef := by
  let N := C.normalization
  let P := N.toUnitalCPProjection hU hUU
  let e := N.rangeEquiv hUU
  let Y : Matrix (Fin k) (Fin k) P.Range := X.map (fun x => P.ofRange (e x))
  have hEq : ∀ i, C.coordinates.evalMatrix i Y = blockMatrix (X.map C.theta) i := fun _ => rfl
  have hOrder := C.coordinates.inherited_pos_iff Y
  simp only [hEq] at hOrder
  rw [← hOrder]
  constructor
  · exact N.rangeEquiv_cp hUU k X
  · intro hY
    have hu := N.rangeEquiv_symm_cp hUU k (X.map e) hY
    convert hu using 1
    ext ⟨i, a⟩ ⟨j, b⟩
    change ((X i j : U.toLinearMap.range) : ComplexMatrix d) a b =
      ((e.symm (e (X i j)) : U.toLinearMap.range) : ComplexMatrix d) a b
    rw [e.symm_apply_apply]

theorem theta_pos_iff (X : U.toLinearMap.range) :
    (X : ComplexMatrix d).PosSemidef ↔ ∀ i, (C.theta X i).PosSemidef := by
  let Y : Matrix (Fin 1) (Fin 1) U.toLinearMap.range := fun _ _ => X
  have hy := C.theta_amplification_pos_iff Y
  constructor
  · intro hX i
    exact ((hy.mp (hX.submatrix Prod.snd)) i).submatrix (fun a => (0, a))
  · intro hX
    exact (hy.mpr (fun i => (hX i).submatrix Prod.snd)).submatrix (fun a => (0, a))

theorem transport_cp (f : U.toLinearMap.range → U.toLinearMap.range) (hf : IsCPOn f) :
    IsBlockCP (fun X => C.theta (f (C.theta.symm X))) := by
  intro k Y hY
  let Z := Y.map C.theta.symm
  have hZ : (inheritedRangeMatrix Z).PosSemidef := by
    apply (C.theta_amplification_pos_iff Z).mpr
    have he : Z.map C.theta = Y := by
      apply Matrix.ext
      intro i j
      change C.theta (C.theta.symm (Y i j)) = Y i j
      rw [C.theta.apply_symm_apply]
    rwa [he]
  have hS := hf k Z hZ
  exact (C.theta_amplification_pos_iff (Z.map f)).mp hS

theorem inducedMap_cp {T : MatrixMap d} (hT : IsCP T) : IsBlockCP (C.inducedMap T) :=
  C.transport_cp (rangeSandwich U T) (rangeSandwich_cp hT hU)

theorem trace_nonneg {X : C.algebra} (hX : ∀ i, (X i).PosSemidef) : 0 ≤ C.trace X := by
  exact matrixTrace_nonneg ((C.theta_pos_iff (C.theta.symm X)).mpr (by simpa using hX))

theorem trace_pos_of_ne_zero {X : C.algebra} (hX : ∀ i, (X i).PosSemidef) (hNZ : X ≠ 0) :
    0 < C.trace X := by
  have hP := (C.theta_pos_iff (C.theta.symm X)).mpr (by simpa using hX)
  apply (matrixTrace_pos_iff hP).mpr
  intro h
  have hz : C.theta.symm X = 0 := Subtype.ext h
  exact hNZ (C.theta.symm.injective (by rw [hz, map_zero]))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : QuotientDatum d V}

theorem start_lower_bound (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber) :
    ∀ i, ((C.start D : C.algebra) i - (D.μ₀ : ℂ) • (1 : ComplexMatrix (C.blockSize i))).PosSemidef := by
  let X : U.toLinearMap.range := ⟨U D.X₀, ⟨D.X₀, rfl⟩⟩
  let I : U.toLinearMap.range := ⟨U 1, ⟨1, rfl⟩⟩
  have h := (C.theta_pos_iff (X - (D.μ₀ : ℂ) • I)).mp (S.cornerQuotient_lower_bound hF)
  rw [map_sub, map_smul, show C.theta I = 1 from C.theta_unit] at h
  exact h

theorem start_posDef (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber) (i) :
    (((C.start D).val) i).PosDef := by
  have hp : ((D.μ₀ : ℂ) • (1 : ComplexMatrix (C.blockSize i))).PosDef :=
    Matrix.PosDef.one.smul (by exact_mod_cast D.μ₀_pos)
  simpa using Matrix.PosDef.posSemidef_add (C.start_lower_bound S hF i) hp

theorem reachable_positive_span :
    Submodule.span ℝ {X : C.algebra | X ∈ C.reachable D ∧ ∀ i, (X i).PosSemidef} = C.reachable D := by
  let R := IntertwiningSemigroup.cornerReachable D U
  let φ : D.R →ₗ[ℝ] R := ((U.toLinearMap.restrictScalars ℝ).comp D.R.subtype).codRestrict R
    (fun X => ⟨X, X.property, rfl⟩)
  let f := (C.encodeReachable D).comp φ
  have hφ : Function.Surjective φ := by
    rintro ⟨X, ⟨Y, hY, h⟩⟩
    exact ⟨⟨Y, hY⟩, Subtype.ext h⟩
  let K := Submodule.span ℝ {X : C.algebra | X ∈ C.reachable D ∧ ∀ i, (X i).PosSemidef}
  have hK : (⊤ : Submodule ℝ D.R) ≤ K.comap f := by
    rw [← D.span_positive_subtype]
    apply Submodule.span_le.mpr
    intro X hX
    apply Submodule.subset_span
    refine ⟨⟨φ X, rfl⟩, (C.theta_pos_iff ⟨U X, ⟨X, rfl⟩⟩).mp ?_⟩
    exact hU.pos hX
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hX => hX.1)
  · rintro _ ⟨X, rfl⟩
    obtain ⟨Y, rfl⟩ := hφ X
    exact hK Submodule.mem_top

theorem quotient_cone_eq (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber) :
    C.quotient S hF '' {X : C.reachable D | ∀ i, ((X : C.algebra) i).PosSemidef} = D.positiveCone := by
  unfold QuotientDatum.positiveCone
  rw [← S.cornerQuotient_cone_eq hF]
  let e := C.reachableEquiv D
  have hPSD (X : IntertwiningSemigroup.cornerReachable D U) :
      (X : ComplexMatrix d).PosSemidef ↔ ∀ i, ((e X : C.algebra) i).PosSemidef := by
    have h : (X : ComplexMatrix d) ∈ U.toLinearMap.range := by
      obtain ⟨A, _, hA⟩ := X.property
      exact ⟨A, hA⟩
    exact C.theta_pos_iff ⟨X, h⟩
  have hq (X : IntertwiningSemigroup.cornerReachable D U) :
      C.quotient S hF (e X) = S.cornerQuotient hF X := by
    change S.cornerQuotient hF (e.symm (e X)) = _
    rw [e.symm_apply_apply]
  ext v
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, rfl⟩ := e.surjective X
    exact ⟨Y, (hPSD Y).mpr hX, (hq Y).symm⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨e X, (hPSD X).mp hX, hq X⟩

theorem block_unit_lift [FiniteDimensional ℝ V] (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hRank : ∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T)
    (g : (Module.End ℝ V)ˣ) (hg : g ∈ S.units) :
    ∃ F : C.algebra ≃ₗ[ℂ] C.algebra, IsBlockCP F ∧ IsBlockCP F.symm ∧
      ∃ h : ∀ X : C.reachable D, F X ∈ C.reachable D,
        Set.MapsTo F.symm (C.reachable D : Set C.algebra) (C.reachable D : Set C.algebra) ∧
        ∀ X : C.reachable D, C.quotient S hF ⟨F X, h X⟩ = (g : Module.End ℝ V) (C.quotient S hF X) := by
  obtain ⟨T, f, hT, hcp, hcp', hAct⟩ := S.exists_range_lift_of_unit hF hUU hRank g hg
  let F := C.theta.symm.trans (f.trans C.theta)
  have hEq (X : C.algebra) : F X = C.inducedMap T X :=
    congrArg C.theta (Subtype.ext (hAct (C.theta.symm X)))
  obtain ⟨hr, hq⟩ := C.inducedMap_intertwines S hF hT
  let hF' (X : C.reachable D) : F X ∈ C.reachable D := (hEq X).symm ▸ hr X
  let FR : C.reachable D →ₗ[ℝ] C.reachable D := (F.toLinearMap.restrictScalars ℝ).restrict
    (fun x hx => hF' ⟨x, hx⟩)
  have hInj : Function.Injective FR := fun x y h => Subtype.ext (F.injective (congrArg Subtype.val h))
  have hSurj : Function.Surjective FR := (LinearMap.injective_iff_surjective).mp hInj
  refine ⟨F, C.transport_cp f hcp, C.transport_cp f.symm hcp', hF', ?_, ?_⟩
  · intro X hX
    obtain ⟨Y, hY⟩ := hSurj ⟨X, hX⟩
    have he : F Y = X := congrArg Subtype.val hY
    rw [← he, F.symm_apply_apply]
    exact Y.property
  · intro X
    exact (congrArg (C.quotient S hF) (Subtype.ext (hEq X))).trans (hq X)

end BlockCorner

namespace IntertwiningSemigroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : QuotientDatum d V}

theorem exists_blockCorner_of_fiber (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (hUU : U * U = U) : Nonempty (BlockCorner U (S.cp (g := 1) hF) hUU) :=
  exists_blockCorner (S.cp (g := 1) hF) hUU (fun he => S.zero_notMem_fiber (he ▸ hF))

theorem exists_least_rank_blockCorner (S : IntertwiningSemigroup D) :
    ∃ (U : MatrixMap d) (hF : U ∈ S.fiber) (hUU : U * U = U),
      (∀ T ∈ S.fiber, endomorphismRank U ≤ endomorphismRank T) ∧
      Nonempty (BlockCorner U (S.cp (g := 1) hF) hUU) := by
  obtain ⟨U, hF, _, hUU, hRank⟩ := S.exists_leastRank_fiber_idempotent
  exact ⟨U, hF, hUU, hRank, S.exists_blockCorner_of_fiber hF hUU⟩

end IntertwiningSemigroup

end FiniteMemory
