/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.UnitLift
public import FiniteMemory.Corner.JointSemigroup
public import FiniteMemory.Corner.MatrixCompression

@[expose] public section

noncomputable section

namespace FiniteMemory

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ}

/-- Positivity at every matrix level for maps between inherited matrix subspaces. -/
def IsCPOn {m : ℕ} {R : Submodule ℂ (ComplexMatrix d)} {S : Submodule ℂ (ComplexMatrix m)}
    (F : R → S) : Prop :=
  ∀ n (Y : Matrix (Fin n) (Fin n) R),
    (show AlbertSequential.AncillaMatrix n d from fun i j => ((Y i.1 j.1 : R) : ComplexMatrix d) i.2 j.2).PosSemidef →
    (show AlbertSequential.AncillaMatrix n m from fun i j => ((F (Y i.1 j.1) : S) : ComplexMatrix m) i.2 j.2).PosSemidef

theorem IsCPOn.of_rectAmbient {m : ℕ} {R : Submodule ℂ (ComplexMatrix d)}
    {S : Submodule ℂ (ComplexMatrix m)} {F : R → S}
    {T : ComplexMatrix d → ComplexMatrix m} (hT : RectAmplifiesPositive T)
    (hF : ∀ X : R, (F X : ComplexMatrix m) = T X) : IsCPOn F := by
  intro n Y hY
  have h := hT n _ hY
  convert h using 1
  ext ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun M : ComplexMatrix m => M a b) (hF (Y i j))

theorem IsCPOn.of_ambient {R S : Submodule ℂ (ComplexMatrix d)} {F : R → S}
    {T : MatrixMap d} (hT : IsCP T) (hF : ∀ X : R, (F X : ComplexMatrix d) = T X) : IsCPOn F :=
  IsCPOn.of_rectAmbient hT hF

namespace IntertwiningSemigroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : QuotientDatum d V}

/-- The same congruence lift expressed as a complete order automorphism of the complex range. -/
theorem exists_range_unit_lift (P : IntertwiningSemigroup D) {U : MatrixMap d}
    (hU : U ∈ P.fiber) (hUU : U * U = U)
    (hRank : ∀ T ∈ P.fiber, endomorphismRank U ≤ endomorphismRank T)
    {g g' : V →L[ℝ] V} (hg : g * g' = 1) (hg' : g' * g = 1)
    {T T' : MatrixMap d} (hT : (T, g) ∈ P.members) (hT' : (T', g') ∈ P.members) :
    ∃ F : U.toLinearMap.range ≃ₗ[ℂ] U.toLinearMap.range,
      IsCPOn F ∧ IsCPOn F.symm ∧
      ∀ X : U.toLinearMap.range, (F X : ComplexMatrix d) = (U * T * U) X := by
  obtain ⟨B, hF, hB, hUB, _, hFB, hBF⟩ := P.exists_sandwiched_unit_lift hU hUU hRank hg hg' hT hT'
  let R := U.toLinearMap.range
  let A := U * T * U
  let f : R →ₗ[ℂ] R := (A.toLinearMap.comp R.subtype).codRestrict R (by
    intro X
    exact ⟨T (U X), rfl⟩)
  let b : R →ₗ[ℂ] R := (B.toLinearMap.comp R.subtype).codRestrict R (by
    intro X
    refine ⟨B X, ?_⟩
    exact congrArg (fun F : MatrixMap d => F X) hUB)
  have hFix (X : R) : U X = (X : ComplexMatrix d) := by
    obtain ⟨Z, hZ⟩ := X.property
    change U Z = (X : ComplexMatrix d) at hZ
    rw [← hZ]
    exact congrArg (fun F : MatrixMap d => F Z) hUU
  let e : R ≃ₗ[ℂ] R :=
    { f with
      invFun := b
      left_inv := fun X => Subtype.ext <| (congrArg (fun F : MatrixMap d => F X) hBF).trans (hFix X)
      right_inv := fun X => Subtype.ext <| (congrArg (fun F : MatrixMap d => F X) hFB).trans (hFix X) }
  exact ⟨e, IsCPOn.of_ambient (P.cp hF) (fun _ => rfl),
    IsCPOn.of_ambient (P.cp hB) (fun _ => rfl), fun _ => rfl⟩

/-- The real reachable subspace in the idempotent range. -/
def cornerReachable (D : QuotientDatum d V) (U : MatrixMap d) : Submodule ℝ (ComplexMatrix d) :=
  D.R.map (U.toLinearMap.restrictScalars ℝ)

theorem cornerReachable_le (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber) :
    cornerReachable D U ≤ D.R := by
  obtain ⟨hR, hq⟩ := P.intertwines (g := 1) hU
  rintro _ ⟨X, hX, rfl⟩
  exact hR ⟨X, hX⟩

def cornerQuotient (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber) :
    cornerReachable D U →ₗ[ℝ] V :=
  D.q.comp (Submodule.inclusion (P.cornerReachable_le hU))

theorem cornerQuotient_apply_image (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber)
    (X : D.R) (hX : U X ∈ cornerReachable D U) : P.cornerQuotient hU ⟨U X, hX⟩ = D.q X := by
  obtain ⟨hR, hq⟩ := P.intertwines (g := 1) hU
  exact hq X

theorem cornerQuotient_surjective (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber) :
    Function.Surjective (P.cornerQuotient hU) := by
  intro v
  obtain ⟨X, rfl⟩ := D.surjective v
  exact ⟨⟨U X, ⟨X, X.property, rfl⟩⟩, P.cornerQuotient_apply_image hU X _⟩

theorem cornerQuotient_cone_eq (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber) :
    (P.cornerQuotient hU) '' {X : cornerReachable D U | (X : ComplexMatrix d).PosSemidef} =
      D.q '' {X : D.R | (X : ComplexMatrix d).PosSemidef} := by
  ext v
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, P.cornerReachable_le hU X.property⟩, hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨U X, ⟨X, X.property, rfl⟩⟩, (P.cp (g := 1) hU).pos hX,
      P.cornerQuotient_apply_image hU X _⟩

theorem cornerQuotient_trace (P : IntertwiningSemigroup D) {U : MatrixMap d} (hU : U ∈ P.fiber)
    (X : cornerReachable D U) : matrixTrace (X : ComplexMatrix d) = D.u (P.cornerQuotient hU X) :=
  D.trace_eq ⟨X, P.cornerReachable_le hU X.property⟩

theorem cornerQuotient_lower_bound (P : IntertwiningSemigroup D) {U : MatrixMap d}
    (hU : U ∈ P.fiber) : (U D.X₀ - (D.μ₀ : ℂ) • U 1).PosSemidef := by
  have h := (P.cp (g := 1) hU).pos D.lower_bound
  rwa [map_sub, map_smul] at h

theorem cornerQuotient_induced (P : IntertwiningSemigroup D) {U : MatrixMap d}
    (hU : U ∈ P.fiber) (hUU : U * U = U) {T : MatrixMap d} {g : V →L[ℝ] V}
    (hT : (T, g) ∈ P.members) : ∃ h : ∀ X : cornerReachable D U, (U * T * U) X ∈ cornerReachable D U,
      IsCP (U * T * U) ∧ ∀ X : cornerReachable D U, P.cornerQuotient hU ⟨(U * T * U) X, h X⟩ =
        g (P.cornerQuotient hU X) := by
  obtain ⟨hTR, hTq⟩ := P.intertwines hT
  have hFix (X : cornerReachable D U) : U X = (X : ComplexMatrix d) := by
    obtain ⟨Y, _, hy⟩ := X.property
    change U Y = (X : ComplexMatrix d) at hy
    rw [← hy]
    exact congrArg (fun F : MatrixMap d => F Y) hUU
  have hMem (X : cornerReachable D U) : T (U X) ∈ D.R := by
    rw [hFix X]
    exact hTR ⟨X, P.cornerReachable_le hU X.property⟩
  refine ⟨fun X => ⟨T (U X), hMem X, rfl⟩, ((P.cp (g := 1) hU).mul (P.cp hT)).mul (P.cp (g := 1) hU), fun X => ?_⟩
  refine (P.cornerQuotient_apply_image hU ⟨T (U X), hMem X⟩ _).trans ?_
  change D.q ⟨T (U X), hMem X⟩ = g (D.q ⟨X, P.cornerReachable_le hU X.property⟩)
  have hEq : (⟨T (U X), hMem X⟩ : D.R) = ⟨T X, hTR ⟨X, P.cornerReachable_le hU X.property⟩⟩ :=
    Subtype.ext (congrArg T (hFix X))
  rw [hEq]
  exact hTq ⟨X, P.cornerReachable_le hU X.property⟩

theorem exists_range_lift_of_unit [FiniteDimensional ℝ V] (P : IntertwiningSemigroup D)
    {U : MatrixMap d} (hU : U ∈ P.fiber) (hUU : U * U = U)
    (hRank : ∀ T ∈ P.fiber, endomorphismRank U ≤ endomorphismRank T)
    (g : (Module.End ℝ V)ˣ) (hg : g ∈ P.units) :
    ∃ (T : MatrixMap d) (F : U.toLinearMap.range ≃ₗ[ℂ] U.toLinearMap.range),
      (T, continuousEnd g.val) ∈ P.members ∧ IsCPOn F ∧ IsCPOn F.symm ∧
      ∀ X : U.toLinearMap.range, (F X : ComplexMatrix d) = (U * T * U) X := by
  obtain ⟨h₁, h₂⟩ := (Submonoid.mem_units_iff P.projected g).mp hg
  have hlift {f : Module.End ℝ V} (hf : f ∈ P.projected) :
      ∃ T : MatrixMap d, (T, continuousEnd f) ∈ P.members := by
    obtain ⟨⟨T, G⟩, hTG, heq⟩ := hf
    have h : G = continuousEnd f := ContinuousLinearMap.ext fun x => LinearMap.congr_fun heq x
    exact ⟨T, h ▸ hTG⟩
  obtain ⟨T, hT⟩ := hlift h₁
  obtain ⟨S, hS⟩ := hlift h₂
  have hI₁ : continuousEnd g.val * continuousEnd (g⁻¹ : (Module.End ℝ V)ˣ).val = 1 :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun g.val_inv x
  have hI₂ : continuousEnd (g⁻¹ : (Module.End ℝ V)ˣ).val * continuousEnd g.val = 1 :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun g.inv_val x
  obtain ⟨F, hF, hF', hAct⟩ := P.exists_range_unit_lift hU hUU hRank hI₁ hI₂ hT hS
  exact ⟨T, F, hT, hF, hF', hAct⟩

end IntertwiningSemigroup

end FiniteMemory
