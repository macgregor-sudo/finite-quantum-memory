module

public import FiniteMemory.Jordan.FrameCartan
public import FiniteMemory.Jordan.NativeCentralizerLie

/-! The split Cartan and the Cartan of its compact centralizer. -/

@[expose] public section
noncomputable section

open Module

namespace FiniteMemory.Jordan.Native

local notation "𝔤" => data.reducedStructureLie
local notation "𝔞" => standardFrame.splitCartan
local notation "𝔪" => frameFixedLie

def compactCartanPart (H : LieSubalgebra ℝ 𝔤) : LieSubalgebra ℝ 𝔪 :=
  H.comap frameFixedInReducedLie

theorem mem_compactCartanPart (H : LieSubalgebra ℝ 𝔤) (D : 𝔪) :
    D ∈ compactCartanPart H ↔ frameFixedInReducedLie D ∈ H := Iff.rfl

theorem frameFixedInReducedLie_commutes_split (D : 𝔪) (A : 𝔞) :
    ⁅A.val, frameFixedInReducedLie D⁆ = 0 := by
  obtain ⟨a, ha⟩ := A.property
  rw [← ha, frameFixedInReducedLie_commutes]

theorem exists_compactCartanPart_add_of_mem (H : LieSubalgebra ℝ 𝔤) (hs : 𝔞 ≤ H)
    (hc : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) {Z : 𝔤} (hZ : Z ∈ H) :
    ∃ D ∈ compactCartanPart H, ∃ A : 𝔞, frameFixedInReducedLie D + A.val = Z := by
  have hcen : Z ∈ standardFrame.frameDiagonalCentralizer := by
    apply (standardFrame.mem_frameDiagonalCentralizer Z).mpr
    intro a
    exact hc _ (hs ⟨a, rfl⟩) Z hZ
  obtain ⟨⟨D, A⟩, hDA⟩ := frameDiagonalCentralizerEquiv.surjective ⟨Z, hcen⟩
  have he : (frameDiagonalCentralizerEquiv (D, A)).val = Z :=
    congrArg (fun X : standardFrame.frameDiagonalCentralizer => X.val) hDA
  rw [frameDiagonalCentralizerEquiv_apply] at he
  refine ⟨D, (mem_compactCartanPart H D).mpr ?_, A, he⟩
  have hh : frameFixedInReducedLie D = Z - A.val := by rw [← he, add_sub_cancel_right]
  rw [hh]
  exact H.sub_mem hZ (hs A.property)

theorem compactCartanPart_isCartan (H : LieSubalgebra ℝ 𝔤) (hH : H.IsCartanSubalgebra)
    (hs : 𝔞 ≤ H) (hc : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) :
    (compactCartanPart H).IsCartanSubalgebra := by
  have hInj : Function.Injective frameFixedInReducedLie := by
    intro D D' h
    have he := congrArg (fun X : 𝔤 => X.val) h
    rw [frameFixedInReducedLie_val, frameFixedInReducedLie_val] at he
    exact Subtype.ext (Subtype.ext he)
  have hComm {D E : 𝔪} (hD : D ∈ compactCartanPart H) (hE : E ∈ compactCartanPart H) : ⁅D, E⁆ = 0 := by
    apply hInj
    rw [LieHom.map_lie, map_zero]
    exact hc _ ((mem_compactCartanPart H D).mp hD) _ ((mem_compactCartanPart H E).mp hE)
  let : LieModule.IsTrivial (compactCartanPart H) (compactCartanPart H) :=
    ⟨fun X Y => Subtype.ext (hComm X.property Y.property)⟩
  refine ⟨inferInstance, le_antisymm ?_ (compactCartanPart H).le_normalizer⟩
  intro D hD
  apply (mem_compactCartanPart H D).mpr
  rw [← hH.self_normalizing]
  apply (H.mem_normalizer_iff' _).mpr
  intro X hX
  obtain ⟨E, hE, A, rfl⟩ := exists_compactCartanPart_add_of_mem H hs hc hX
  rw [add_lie, frameFixedInReducedLie_commutes_split, add_zero, ← LieHom.map_lie]
  exact (mem_compactCartanPart H _).mp (((compactCartanPart H).mem_normalizer_iff' D).mp hD E hE)

theorem exists_cartan_with_compactCartan :
    ∃ H : LieSubalgebra ℝ 𝔤, H.IsCartanSubalgebra ∧ (compactCartanPart H).IsCartanSubalgebra ∧
      𝔞 ≤ H ∧ (∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) := by
  obtain ⟨H, hH, hs, hc, _, _⟩ := standardFrame.exists_traceAdjointStable_Cartan_containing_split isSimple
  exact ⟨H, hH, compactCartanPart_isCartan H hH hs hc, hs, hc⟩

theorem finrank_cartan_eq_add (H : LieSubalgebra ℝ 𝔤) (hs : 𝔞 ≤ H)
    (hc : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) :
    finrank ℝ H = finrank ℝ (compactCartanPart H) + finrank ℝ 𝔞 := by
  let T := compactCartanPart H
  let f : T × 𝔞 →ₗ[ℝ] (𝔪 × 𝔞) :=
    ((T.incl.toLinearMap).comp (LinearMap.fst ℝ T 𝔞)).prod (LinearMap.snd ℝ T 𝔞)
  let g : T × 𝔞 →ₗ[ℝ] 𝔤 := standardFrame.frameDiagonalCentralizer.incl.toLinearMap.comp
    (frameDiagonalCentralizerEquiv.toLinearEquiv.toLinearMap.comp f)
  have hg (D : T) (A : 𝔞) : g (D, A) = frameFixedInReducedLie D.val + A.val :=
    frameDiagonalCentralizerEquiv_apply D.val A
  let e : (T × 𝔞) →ₗ[ℝ] H := g.codRestrict H.toSubmodule (by
    rintro ⟨D, A⟩
    rw [hg]
    exact H.add_mem ((mem_compactCartanPart H D.val).mp D.property) (hs A.property))
  have hi : Function.Injective e := by
    rintro ⟨D, A⟩ ⟨D', A'⟩ h
    have h₀ := congrArg (fun Z : H => Z.val) h
    change (frameDiagonalCentralizerEquiv (D.val, A)).val =
      (frameDiagonalCentralizerEquiv (D'.val, A')).val at h₀
    have he := frameDiagonalCentralizerEquiv.injective (Subtype.ext h₀)
    exact Prod.ext (Subtype.ext (congrArg (fun p : 𝔪 × 𝔞 => p.1) he))
      (congrArg (fun p : 𝔪 × 𝔞 => p.2) he)
  have hsurj : Function.Surjective e := by
    intro Z
    obtain ⟨D, hD, A, he⟩ := exists_compactCartanPart_add_of_mem H hs hc Z.property
    refine ⟨(⟨D, hD⟩, A), Subtype.ext ?_⟩
    exact (hg ⟨D, hD⟩ A).trans he
  rw [← (LinearEquiv.ofBijective e ⟨hi, hsurj⟩).finrank_eq, Module.finrank_prod]

end FiniteMemory.Jordan.Native
