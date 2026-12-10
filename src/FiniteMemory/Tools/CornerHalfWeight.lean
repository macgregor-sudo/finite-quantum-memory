/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Amplitudes.HalfWeight
public import FiniteMemory.Corner.Compression
public import FiniteMemory.Tools.ComplexLieAction
public import FiniteMemory.Tools.CornerAmplitude
public import FiniteMemory.Tools.ObservedHighestWeight
public import TauCeti.Algebra.Lie.Killing.BaseChange

@[expose] public section

namespace FiniteMemory.Tools

open LieAlgebra LieModule Module TauCeti
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {r : ℕ} {n : Fin r → ℕ}

/-- The action on the column space of a single complexified block. -/
noncomputable def blockComplexRepresentation (s : L →ₗ⁅ℝ⁆ BlockMatrices n) (k : Fin r) :
    (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ End ℂ (Fin (n k) → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (n k))).toAlgHom.toLieHom.comp <|
    complexifyLieHom ((Pi.evalAlgHom ℝ (fun i => ComplexMatrix (n i)) k).toLieHom.comp s)

variable [FiniteDimensional ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
  {H : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)} [H.IsCartanSubalgebra]
  {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Some block contains an irreducible constituent with half of the
observed highest restricted weight. The equation records its full complex restriction. -/
def HasBlockHalfWeight (s : L →ₗ⁅ℝ⁆ BlockMatrices n)
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H) (lam : E →ₗ[ℝ] ℝ) : Prop :=
  ∃ k : Fin r,
    let f := blockComplexRepresentation s k
    let _ : LieRingModule (ℂ ⊗[ℝ] L) (Fin (n k) → ℂ) := LieRingModule.compLieHom _ f
    let _ : LieModule ℂ (ℂ ⊗[ℝ] L) (Fin (n k) → ℂ) := LieModule.compLieHom _ f
    ∃ (N : LieSubmodule ℂ (ℂ ⊗[ℝ] L) (Fin (n k) → ℂ)) (μ : Dual ℂ H) (z : N),
      LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] L) N ∧ IsHighestWeightVector base μ z ∧
      IsDominantIntegral base μ ∧ (∀ a, 2 * μ (ι a) = (lam a : ℂ)) ∧
      finrank ℂ N ≤ n k

end FiniteMemory.Tools

section OperatorModules

open FiniteMemory.Tools Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (G : Subgroup (V →L[ℝ] V)ˣ)

/-- The model Lie algebra's derivative acts on the underlying real vector space. -/
noncomputable def FiniteMemory.Tools.operatorSubgroupEndAction :
    operatorSubgroupLie G →ₗ⁅ℝ⁆ End ℝ V :=
  (End.toContinuousLinearMap (𝕜 := ℝ) V).symm.toAlgHom.toLieHom.comp (operatorSubgroupLieIncl G)

noncomputable local instance halfWeightModelLieRingModule : LieRingModule (operatorSubgroupLie G) V :=
  LieRingModule.compLieHom V (operatorSubgroupEndAction G)

local instance halfWeightModelLieModule : LieModule ℝ (operatorSubgroupLie G) V :=
  LieModule.compLieHom V (operatorSubgroupEndAction G)

namespace FiniteMemory.BlockCorner

open Amplitudes LieAlgebra LieModule Module TauCeti Tools
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : QuotientDatum d V} {G : Subgroup (V →L[ℝ] V)ˣ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option hygiene false in
local notation "L" => operatorSubgroupLie G
set_option hygiene false in
local notation "Lℂ" => (ℂ ⊗[ℝ] L)

variable [FiniteDimensional ℝ L] [IsKilling ℂ Lℂ]
  {H : LieSubalgebra ℂ Lℂ} [H.IsCartanSubalgebra]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The range of a minimal-rank idempotent supplies all positivity and observable quotient
data for the half-weight theorem. The split Cartan data are provided in compatible
complex coordinates, with the highest restricted eigenvalue on the chosen chamber. -/
private theorem hasBlockHalfWeight_of_lieAction (C : BlockCorner U hU hUU)
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (s : L →ₗ⁅ℝ⁆ C.algebra)
    (lift : ∀ Z (x : C.reachable D), ∃ y : C.reachable D,
      (∀ k, y.val k = s Z k * x.val k + x.val k * (s Z k)ᴴ) ∧
        C.quotient S hF y = operatorSubgroupLieIncl G Z (C.quotient S hF x))
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H)
    (a : E →ₗ[ℝ] L) (hι : ∀ e, (ι e : Lℂ) = 1 ⊗ₜ[ℝ] a e)
    (C₀ : Set E) {x : E} (hx : x ∈ interior C₀)
    (positive : ∀ j ∈ base.support, 0 ≤ (((IsKilling.rootSystem H).root j) (ι x)).re)
    (split : ∀ e j, j ∈ base.support → (((IsKilling.rootSystem H).root j) (ι e)).im = 0)
    (lam : E →ₗ[ℝ] ℝ)
    (dominates : ∀ e ∈ C₀, ∀ t, End.HasEigenvalue (operatorSubgroupLieIncl G (a e)).toLinearMap t → t ≤ lam e)
    (topEigen : End.HasEigenvalue (operatorSubgroupLieIncl G (a x)).toLinearMap (lam x)) :
    HasBlockHalfWeight s base ι lam := by
  let s₀ (k : Fin C.blockCount) := blockComplexRepresentation s k
  let _ (k : Fin C.blockCount) : LieRingModule Lℂ (Fin (C.blockSize k) → ℂ) :=
    LieRingModule.compLieHom _ (s₀ k)
  let _ (k : Fin C.blockCount) : LieModule ℂ Lℂ (Fin (C.blockSize k) → ℂ) :=
    LieModule.compLieHom _ (s₀ k)
  let A (e : E) := s (a e)
  let B (e : E) := (operatorSubgroupLieIncl G (a e)).toLinearMap
  have hAction e k (v : Fin (C.blockSize k) → ℂ) :
      A e k *ᵥ v = ⁅(ι e : Lℂ), v⁆ := by
    change A e k *ᵥ v = s₀ k (ι e : Lℂ) v
    rw [hι]
    change A e k *ᵥ v = Matrix.toLinAlgEquiv'
      (complexifyLieHom ((Pi.evalAlgHom ℝ (fun i => ComplexMatrix (C.blockSize i)) k).toLieHom.comp s)
        (1 ⊗ₜ[ℝ] a e)) v
    rw [complexifyLieHom_tmul, one_smul]
    rfl
  have hInv e z (hz : z ∈ C.reachable D) : congruenceGenerator (A e) z ∈ C.reachable D := by
    obtain ⟨y, hy, _⟩ := lift (a e) ⟨z, hz⟩
    exact (show y.val = congruenceGenerator (A e) z from funext hy) ▸ y.property
  have hInter e (z : C.reachable D) :
      B e (C.quotient S hF z) =
        C.quotient S hF ⟨congruenceGenerator (A e) z, hInv e z z.property⟩ := by
    obtain ⟨y, hy, hq⟩ := lift (a e) z
    have he : y = ⟨congruenceGenerator (A e) z, hInv e z z.property⟩ := Subtype.ext (funext hy)
    rw [← he]
    exact hq.symm
  obtain ⟨k, N, μ, z, hI, hh, hμ, hrest, hdim⟩ :=
    halfWeight_of_blockLieAction base ι C₀ hx positive split A B hAction
      (C.reachable D) (C.quotient S hF) (C.quotient_surjective S hF)
      hInv hInter C.trace D.u (fun _ h hn => (C.trace_pos_of_ne_zero h hn).ne')
      (C.quotient_trace S hF) (C.start D) (C.start_posDef S hF) lam dominates topEigen
  exact ⟨k, N, μ, z, hI, hh, hμ, hrest, hdim⟩

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The range of a minimal-rank idempotent contains a half-weight constituent for the observed
irreducible complexification and the chosen compatible split Cartan and positive chamber. -/
theorem hasBlockHalfWeight_of_highestWeight
    [LieModule.IsIrreducible ℂ Lℂ (ℂ ⊗[ℝ] V)]
    (C : BlockCorner U hU hUU) (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (s : L →ₗ⁅ℝ⁆ C.algebra)
    (lift : ∀ Z (x : C.reachable D), ∃ y : C.reachable D,
      (∀ k, y.val k = s Z k * x.val k + x.val k * (s Z k)ᴴ) ∧
        C.quotient S hF y = operatorSubgroupLieIncl G Z (C.quotient S hF x))
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H)
    (a : E →ₗ[ℝ] L) (hι : ∀ e, (ι e : Lℂ) = 1 ⊗ₜ[ℝ] a e)
    (C₀ : Set E) {x : E} (hx : x ∈ interior C₀)
    (positive : ∀ e ∈ C₀, ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (ι e)).re)
    (split : ∀ e j, j ∈ base.support → (((IsKilling.rootSystem H).root j) (ι e)).im = 0)
    {mu : Dual ℂ H} {v : ℂ ⊗[ℝ] V} (hv : IsHighestWeightVector base mu v) :
    HasBlockHalfWeight s base ι (restrictedReal ι mu) := by
  have hbounds (e : E) (he : e ∈ C₀) :=
    highestRestriction_bounds_and_attains base ι a hι hv (positive e he) (split e)
  exact C.hasBlockHalfWeight_of_lieAction S hF s lift base ι a hι C₀ hx
    (positive x (interior_subset hx)) split (restrictedReal ι mu)
    (fun e he t ht => (hbounds e he).2 t ht) (hbounds x (interior_subset hx)).1

end FiniteMemory.BlockCorner

namespace FiniteMemory

open Amplitudes LieAlgebra LieModule Module TauCeti Tools
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Subgroup (End ℝ V)ˣ} [PreconnectedSpace (operatorGroup G)]
  [HasTrivialRadical ℝ (operatorSubgroupLie (operatorGroup G))]

set_option hygiene false in
local notation "L" => operatorSubgroupLie (operatorGroup G)
set_option hygiene false in
local notation "Lℂ" => (ℂ ⊗[ℝ] L)

noncomputable local instance halfWeightLieFinite : FiniteDimensional ℝ L :=
  finiteDimensional_operatorSubgroupLie _

local instance halfWeightComplexKilling : IsKilling ℂ Lℂ :=
  (TauCeti.isKilling_baseChange_iff ℝ ℂ L).mpr inferInstance

variable {H : LieSubalgebra ℂ Lℂ} [H.IsCartanSubalgebra]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under the density, complex irreducibility and compatible Cartan and chamber hypotheses, a
finite CP realization gives blocks whose matrix sizes sum to at most its dimension, with an
irreducible constituent of the prescribed half-weight. -/
theorem CPRealization.exists_halfWeightAmplitudes
    [LieModule.IsIrreducible ℂ Lℂ (ℂ ⊗[ℝ] V)]
    {A σ : Type*} [Fintype σ] [DecidableEq σ] {p : WordLaw A} {d : ℕ}
    (C : CPRealization p d) (M : LinearModel p V) (hM : M.Minimal) (b : Basis σ ℝ V)
    (hG : @IsClosed _ (endUnitTopology (V := V)) (G : Set (End ℝ V)ˣ))
    (hdense : M.DenseWordUnitsIn b G)
    (base : (IsKilling.rootSystem H).Base) (ι : E →ₗ[ℝ] H)
    (a : E →ₗ[ℝ] L) (hι : ∀ e, (ι e : Lℂ) = 1 ⊗ₜ[ℝ] a e)
    (C₀ : Set E) {x : E} (hx : x ∈ interior C₀)
    (positive : ∀ e ∈ C₀, ∀ j ∈ base.support,
      0 ≤ (((IsKilling.rootSystem H).root j) (ι e)).re)
    (split : ∀ e j, j ∈ base.support → (((IsKilling.rootSystem H).root j) (ι e)).im = 0)
    {mu : Dual ℂ H} {v : ℂ ⊗[ℝ] V} (hv : IsHighestWeightVector base mu v) :
    ∃ (r : ℕ) (n : Fin r → ℕ) (s : L →ₗ⁅ℝ⁆ BlockMatrices n),
      (∑ k, n k) ≤ d ∧ HasBlockHalfWeight s base ι (restrictedReal ι mu) := by
  obtain ⟨T⟩ := exists_compressedRealization C M hM
  let S := T.semigroup
  obtain ⟨U, hF, hUU, hMin, ⟨B⟩⟩ := S.exists_least_rank_blockCorner
  have hU : S.units = M.wordUnits := by
    change T.semigroup.projected.units = M.closedWordSemigroup.units
    rw [T.projected_eq]
  obtain ⟨s, _, hAction⟩ := B.exists_tracelessLieAction S hF hMin b G hG (by rw [hU]; exact hdense)
  exact ⟨B.blockCount, B.blockSize, s, B.blockSize_sum.trans T.dim_le,
    B.hasBlockHalfWeight_of_highestWeight S hF s hAction base ι a hι C₀ hx positive split hv⟩

end FiniteMemory

end OperatorModules
