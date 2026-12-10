module

public import FiniteMemory.Discussion.ComplexConeStandardUniqueness
public import FiniteMemory.Discussion.ComplexConeAmplitudeWeights

@[expose] public section

noncomputable section

open LieAlgebra Module TauCeti
open scoped Matrix.Norms.L2Operator TensorProduct BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {r : ℕ}

local notation "I" => Fin (r + 2)
local notation "SL" => SpecialLinear.sl I ℂ
local notation "T" => specialLinearDiagonalCartan (r+1) ℂ
local notation "N" => I → ℂ

private theorem commuting_factor_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (s t : SL →ₗ⁅ℂ⁆ End ℂ V)
    (hcomm : ∀ A B, Commute (s A) (t B))
    (hir : ∀ W : Submodule ℂ V, (∀ A, Set.MapsTo (s A) W W) →
      (∀ B, Set.MapsTo (t B) W W) → W = ⊥ ∨ W = ⊤)
    (v : V) (hv : v ≠ 0) (ht : ∀ B, t B v = 0) : ∀ B, t B = 0 := by
  let W := ⨅ B : SL, (t B).ker
  have hw (x : V) : x ∈ W ↔ ∀ B, t B x = 0 := by simp [W]
  have hW : W ≠ ⊥ := W.ne_bot_iff.mpr ⟨v, (hw v).mpr ht, hv⟩
  have hs : ∀ A, Set.MapsTo (s A) W W := by
    intro A x hx
    apply (hw _).mpr
    intro B
    have he := congrArg (fun F : End ℂ V => F x) (hcomm A B).eq
    change s A (t B x) = t B (s A x) at he
    rw [(hw _).mp hx B, map_zero] at he
    exact he.symm
  have ht' : ∀ B, Set.MapsTo (t B) W W := by
    intro B x hx
    rw [(hw _).mp hx B]
    exact W.zero_mem
  have htop := (hir W hs ht').resolve_left hW
  intro B
  apply LinearMap.ext
  intro x
  have hx : x ∈ W := by rw [htop]; trivial
  exact (hw x).mp hx B

/-- Every irreducible complex module with a highest vector of the restricted
half-weight is the defining module on exactly one of the two factors. -/
theorem complexHalfWeight_module_unique {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (s : SL × SL →ₗ⁅ℂ⁆ End ℂ V)
    (hir : ∀ W : Submodule ℂ V, (∀ A, Set.MapsTo (s A) W W) → W = ⊥ ∨ W = ⊤)
    (μ ν : Module.Dual ℂ T) (v : V) (hv : v ≠ 0)
    (hleft : ∀ D : T, s (D.val, 0) v = μ D • v)
    (hright : ∀ D : T, s (0, D.val) v = ν D • v)
    (hupperLeft : ∀ (i j : I) (hij : i < j),
      s (SpecialLinear.single i j hij.ne (1 : ℂ), 0) v = 0)
    (hupperRight : ∀ (i j : I) (hij : i < j),
      s (0, SpecialLinear.single i j hij.ne (1 : ℂ)) v = 0)
    (hres : ∀ i : Fin (r+1),
      let D := specialLinearDiagonalCartanBasis (r+1) ℂ i
      s (D.val, D.val) v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v) :
    ∃ e : V ≃ₗ[ℂ] N,
      (∀ A : SL × SL, ∀ x : V, e (s A x) = A.1.val.mulVec (e x)) ∨
      (∀ A : SL × SL, ∀ x : V, e (s A x) = A.2.val.mulVec (e x)) := by
  let L : SL →ₗ⁅ℂ⁆ End ℂ V := s.comp (LieHom.inl ℂ SL SL)
  let R : SL →ₗ⁅ℂ⁆ End ℂ V := s.comp (LieHom.inr ℂ SL SL)
  have sumAction (A B : SL) : s (A,B) = L A + R B := by
    calc
      s (A,B) = s ((A,0) + (0,B)) := by simp
      _ = L A + R B := map_add s (A,0) (0,B)
  have hcomm (A B : SL) : Commute (L A) (R B) := by
    change L A * R B = R B * L A
    apply sub_eq_zero.mp
    change ⁅s (A,0), s (0,B)⁆ = 0
    rw [← s.map_lie]
    have he : ⁅(A,(0 : SL)),((0 : SL),B)⁆ = (0 : SL × SL) := by
      apply Prod.ext
      · change ⁅A,(0 : SL)⁆ = 0
        exact lie_zero A
      · change ⁅(0 : SL),B⁆ = 0
        exact zero_lie B
    rw [he, map_zero]
  have hir' (W : Submodule ℂ V) (hL : ∀ A, Set.MapsTo (L A) W W)
      (hR : ∀ B, Set.MapsTo (R B) W W) : W = ⊥ ∨ W = ⊤ := by
    apply hir
    rintro ⟨A,B⟩ x hx
    rw [sumAction, LinearMap.add_apply]
    exact W.add_mem (hL A hx) (hR B hx)
  have hLabel := complexHalfWeight_labels μ ν
    (typeA_simpleCoroot_integral L μ v hv hleft hupperLeft)
    (typeA_simpleCoroot_integral R ν v hv hright hupperRight) (by
      intro i
      let D := specialLinearDiagonalCartanBasis (r+1) ℂ i
      have hh := hres i
      change s (D.val,D.val) v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v at hh
      rw [sumAction, LinearMap.add_apply, show L D.val v = μ D • v from hleft D,
        show R D.val v = ν D • v from hright D, ← add_smul] at hh
      exact (smul_left_injective ℂ hv) hh)
  rcases hLabel with ⟨hm,hn⟩ | ⟨hm,hn⟩
  · have hR0 (D : T) : R D.val v = 0 := by
      change s (0, D.val) v = 0
      simpa only [hn, LinearMap.zero_apply, zero_smul] using hright D
    have hzero := commuting_factor_zero L R hcomm hir' v hv
      (typeA_weightZero_killed R v hv hR0 hupperRight)
    have hLtop (W : Submodule ℂ V) (hW : ∀ A, Set.MapsTo (L A) W W) :
        W = ⊥ ∨ W = ⊤ := hir' W hW (fun B x _ => by rw [hzero B, LinearMap.zero_apply]; exact W.zero_mem)
    have hdiag (D : T) : L D.val v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v := by
      rw [typeA_firstCoordinate_eq_fundamental, ← hm]
      exact hleft D
    obtain ⟨e,he⟩ := typeA_standard_module_unique L hLtop v hv hdiag hupperLeft
    refine ⟨e, Or.inl ?_⟩
    rintro ⟨A,B⟩ x
    rw [sumAction, hzero B, add_zero]
    exact he A x
  · have hL0 (D : T) : L D.val v = 0 := by
      change s (D.val, 0) v = 0
      simpa only [hm, LinearMap.zero_apply, zero_smul] using hleft D
    have hzero := commuting_factor_zero R L (fun B A => (hcomm A B).symm)
      (fun W hR hL => hir' W hL hR) v hv (typeA_weightZero_killed L v hv hL0 hupperLeft)
    have hRtop (W : Submodule ℂ V) (hW : ∀ B, Set.MapsTo (R B) W W) :
        W = ⊥ ∨ W = ⊤ := hir' W (fun A x _ => by rw [hzero A, LinearMap.zero_apply]; exact W.zero_mem) hW
    have hdiag (D : T) : R D.val v = specialLinearEpsilon (r+1) ℂ (0 : I) D • v := by
      rw [typeA_firstCoordinate_eq_fundamental, ← hn]
      exact hright D
    obtain ⟨e,he⟩ := typeA_standard_module_unique R hRtop v hv hdiag hupperRight
    refine ⟨e, Or.inr ?_⟩
    rintro ⟨A,B⟩ x
    rw [sumAction, hzero A, zero_add]
    exact he B x

end FiniteMemory.HermitianMatrixCoordinates
