/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Jordan.EIVRestriction
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Pi
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced
public import TauCeti.Algebra.Lie.Weights.Dimension
public import Mathlib.Algebra.Lie.Weights.IsSimple

/-! The absolute Cartan type (that of the complexified Lie algebra, not of the restricted roots)
and compact marking for the rank-six, 72-root case. -/

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EIV

open TauCeti Matrix Module

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- Cartan rigidity identifies the full set of roots with that of the pinned integral model,
after extending that model to the same field as the input root system. -/
theorem natCard_eq_numRoots_of_hasCartanType (b : P.Base) {t : DynkinType} (ht : t.Valid)
    (hb : HasCartanType P b t) : Nat.card ι = t.numRoots := by
  let Q₀ := t.simplyConnectedRootDatum ht
  let h₀ := t.toLinearMap_simplyConnectedRootDatum ht
  let Q := rootPairingBaseChange K Q₀ h₀
  let c : Q.Base := rootPairingBaseChangeBase K Q₀ h₀ (t.simplyConnectedBase ht)
  let : Q.IsCrystallographic := isCrystallographic_rootPairingBaseChange K Q₀ h₀
  let : Q₀.IsReduced := t.isReduced_simplyConnectedRootDatum ht
  let : Q.IsReduced := isReduced_rootPairingBaseChange K Q₀ h₀
  let : Q.IsRootSystem := {
    span_root_eq_top := by
      have hli : LinearIndependent K fun i : c.support => Q.root i := c.linearIndepOn_root
      have hcard : Fintype.card c.support = finrank K (Fin t.rank → K) := by
        rw [Fintype.card_coe, Module.finrank_fin_fun]
        change (rootPairingBaseChangeBase K Q₀ h₀ (t.simplyConnectedBase ht)).support.card = _
        rw [support_rootPairingBaseChangeBase, t.card_support_simplyConnectedBase ht]
      apply top_le_iff.mp
      rw [← hli.span_eq_top_of_card_eq_finrank' hcard]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact Set.mem_range_self (i : Fin t.numRoots))
    span_coroot_eq_top := span_range_coroot_rootPairingBaseChange_eq_top K Q₀ h₀
      (t.span_coroot_simplyConnectedRootDatum ht) }
  have hc : HasCartanType Q c t := by
    obtain ⟨f, hf⟩ := (hasCartanType_iff _ _).mp (t.hasCartanType_simplyConnectedRootDatum ht)
    let e := supportEquivRootPairingBaseChangeBase K Q₀ h₀ (t.simplyConnectedBase ht)
    refine (hasCartanType_iff c t).mpr ⟨e.trans f, fun i j => ?_⟩
    exact (cartanMatrix_rootPairingBaseChangeBase K Q₀ h₀ (t.simplyConnectedBase ht) i j).trans (hf _ _)
  obtain ⟨e⟩ := nonempty_equiv_of_hasCartanType b c t hb hc
  simpa only [Nat.card_fin] using Nat.card_congr e.indexEquiv

theorem dynkinType_rank_six_numRoots_seventy_two (t : DynkinType)
    (hr : t.rank = 6) (hn : t.numRoots = 72) :
    t = .E6 ∨ t = .B 6 ∨ t = .C 6 := by
  cases t with
  | A n =>
    have h : n = 6 := hr
    subst n
    norm_num at hn
  | B n =>
    have h : n = 6 := hr
    exact Or.inr (Or.inl (congrArg DynkinType.B h))
  | C n =>
    have h : n = 6 := hr
    exact Or.inr (Or.inr (congrArg DynkinType.C h))
  | D n =>
    have h : n = 6 := hr
    subst n
    norm_num at hn
  | E6 => exact Or.inl rfl
  | E7 | E8 | F4 | G2 => norm_num at hr

variable [P.IsIrreducible]

/-- An irreducible rank-six root system with 72 roots has type `E₆`, `B₆`, or `C₆`. -/
theorem rank_six_cartan_candidates (b : P.Base) (hr : b.support.card = 6) (hn : Nat.card ι = 72) :
    HasCartanType P b .E6 ∨ HasCartanType P b (.B 6) ∨ HasCartanType P b (.C 6) := by
  let t := classifiedDynkinType b
  have hT : HasCartanType P b t := hasCartanType_classifiedDynkinType b
  have ht : t.Valid := valid_classifiedDynkinType b
  have hrt := hT.card_support.symm.trans hr
  have hnt := (natCard_eq_numRoots_of_hasCartanType b ht hT).symm.trans hn
  rcases dynkinType_rank_six_numRoots_seventy_two t hrt hnt with h | h | h
  · exact Or.inl (h ▸ hT)
  · exact Or.inr (Or.inl (h ▸ hT))
  · exact Or.inr (Or.inr (h ▸ hT))

private theorem arms_image_subset {s : Type*} (A : Matrix (Fin 6) (Fin 6) ℤ)
    (f : s ↪ Fin 6) (v : s) (a : Fin 3 ↪ s)
    (hNeg : ∀ i, A (f v) (f (a i)) < 0) :
    Finset.univ.image (fun i => f (a i)) ⊆ neighbors A (f v) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeg i⟩

private theorem arms_image_card {s : Type*} (f : s ↪ Fin 6) (a : Fin 3 ↪ s) :
    (Finset.univ.image (fun i => f (a i))).card = 3 := by
  have hi : Function.Injective (fun i : Fin 3 => f (a i)) := f.injective.comp a.injective
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- A marked simple root adjacent to three marked roots forces type `E₆` and fixes the marked
center and arms in Bourbaki numbering. The labels are zero-based. -/
theorem rank_six_marked_cartan (b : P.Base) (hr : b.support.card = 6) (hn : Nat.card ι = 72)
    (center : b.support) (arms : Fin 3 ↪ b.support)
    (hArms : ∀ i, b.cartanMatrix center (arms i) < 0) :
    ∃ f : b.support ≃ Fin 6,
      (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (f i) (f j)) ∧ f center = 3 ∧
      Finset.univ.image (fun i => f (arms i)) = {1, 2, 4} := by
  have hMark := eiv_compact_subdiagram
  have hDegree (A : Matrix (Fin 6) (Fin 6) ℤ) (f : b.support ≃ Fin 6)
      (hf : ∀ i j, b.cartanMatrix i j = A (f i) (f j)) :
      3 ≤ (neighbors A (f center)).card := by
    have hs := arms_image_subset A f.toEmbedding center arms (fun i => hf center (arms i) ▸ hArms i)
    have hc := Finset.card_le_card hs
    rwa [arms_image_card] at hc
  rcases rank_six_cartan_candidates b hr hn with hE | hB | hC
  · obtain ⟨f, hf⟩ := (hasCartanType_iff b .E6).mp hE
    let e : b.support ≃ Fin 6 := f
    have hf' : ∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (e i) (e j) := by
      intro i j
      change b.cartanMatrix i j = CartanMatrix.E 6 (f i) (f j)
      rw [← DynkinType.cartanMatrix_E6]
      exact hf i j
    have hCtr := (hMark.1 (e center)).mp (hDegree (CartanMatrix.E 6) e hf')
    refine ⟨e, hf', hCtr, ?_⟩
    have hs : Finset.univ.image (fun i => e (arms i)) ⊆ neighbors (CartanMatrix.E 6) (e center) :=
      arms_image_subset (CartanMatrix.E 6) e.toEmbedding center arms
      (fun i => hf' center (arms i) ▸ hArms i)
    have hCardImage : (Finset.univ.image (fun i => e (arms i))).card = 3 :=
      arms_image_card e.toEmbedding arms
    have hCard : (neighbors (CartanMatrix.E 6) (e center)).card ≤
        (Finset.univ.image (fun i => e (arms i))).card := by
      rw [hCardImage, hCtr, hMark.2.1]
      decide
    rw [Finset.eq_of_subset_of_card_le hs hCard, hCtr, hMark.2.1]
  · obtain ⟨f, hf⟩ := (hasCartanType_iff b (.B 6)).mp hB
    simp only [DynkinType.cartanMatrix_B] at hf
    have hlo := hDegree (CartanMatrix.B 6) f hf
    have hhi := hMark.2.2.1 (f center)
    omega
  · obtain ⟨f, hf⟩ := (hasCartanType_iff b (.C 6)).mp hC
    simp only [DynkinType.cartanMatrix_C] at hf
    have hlo := hDegree (CartanMatrix.C 6) f hf
    have hhi := hMark.2.2.2 (f center)
    omega

private def d4ArmIndices : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩

/-- The standard induced compact `D₄` consists of exactly the four black nodes of the E IV diagram,
and its central root is Bourbaki node four. -/
theorem rank_six_compact_D4_cartan (b : P.Base) (hr : b.support.card = 6) (hn : Nat.card ι = 72)
    (D : Fin 4 ↪ b.support)
    (hD : ∀ i j, b.cartanMatrix (D i) (D j) = CartanMatrix.D 4 i j) :
    ∃ f : b.support ≃ Fin 6,
      (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (f i) (f j)) ∧
      Set.range (fun i => f (D i)) = {1, 2, 3, 4} ∧ f (D 1) = 3 := by
  have hStar : ∀ i, b.cartanMatrix (D 1) ((d4ArmIndices.trans D) i) < 0 := by
    have hs : ∀ i, CartanMatrix.D 4 1 (d4ArmIndices i) < 0 := by decide
    intro i
    exact (hD 1 (d4ArmIndices i)).symm ▸ hs i
  obtain ⟨f, hf, hCenter, hArms⟩ := rank_six_marked_cartan b hr hn (D 1) (d4ArmIndices.trans D) hStar
  refine ⟨f, hf, ?_, hCenter⟩
  have hs : Set.range (fun i : Fin 3 => f (D (d4ArmIndices i))) = ({1, 2, 4} : Set (Fin 6)) := by
    have he := congrArg (fun F : Finset (Fin 6) => (F : Set (Fin 6))) hArms
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_insert,
      Finset.coe_singleton, Function.Embedding.trans_apply] using he
  have hSplit : Set.range (fun i : Fin 4 => f (D i)) =
      insert (f (D 1)) (Set.range (fun i : Fin 3 => f (D (d4ArmIndices i)))) := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨1, rfl⟩
      · exact ⟨d4ArmIndices i, rfl⟩
  rw [hSplit, hCenter, hs]
  ext i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

section LieAlgebra

open LieAlgebra LieModule

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The two numerical premises for the classification follow from the splitting Cartan
of dimension six in an algebra of dimension 78. -/
theorem root_counts_of_finrank (b : (IsKilling.rootSystem H).Base)
    (hL : finrank K L = 78) (hH : finrank K H = 6) :
    b.support.card = 6 ∧ Nat.card H.root = 72 := by
  have hRank := Module.finrank_eq_card_basis b.toCoweightBasis
  rw [Fintype.card_coe, hH] at hRank
  have hRoots := finrank_eq_finrank_cartan_add_card_root H
  rw [hL, hH] at hRoots
  refine ⟨hRank.symm, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

/-- In the 78-dimensional simple algebra, a marked induced `D₄` in any base of a
six-dimensional splitting Cartan gives the marked absolute `E₆` diagram. -/
theorem compact_D4_cartan_of_finrank [IsSimple K L] (b : (IsKilling.rootSystem H).Base)
    (hL : finrank K L = 78) (hH : finrank K H = 6) (D : Fin 4 ↪ b.support)
    (hD : ∀ i j, b.cartanMatrix (D i) (D j) = CartanMatrix.D 4 i j) :
    ∃ f : b.support ≃ Fin 6,
      (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (f i) (f j)) ∧
      Set.range (fun i => f (D i)) = {1, 2, 3, 4} ∧ f (D 1) = 3 := by
  obtain ⟨hb, hroots⟩ := root_counts_of_finrank H b hL hH
  exact rank_six_compact_D4_cartan b hb hroots D hD

end LieAlgebra

end FiniteMemory.Jordan.EIV
