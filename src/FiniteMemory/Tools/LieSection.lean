/- SPDX-License-Identifier: Apache-2.0 -/

module

public import TauCeti.Algebra.Lie.LeviDecomposition.Solvable

@[expose] public section

namespace FiniteMemory

open LieAlgebra

/-- A surjective morphism of finite-dimensional Lie algebras onto a semisimple Lie algebra
admits a Lie algebra section in characteristic zero. -/
theorem exists_lieSection_of_surjective_semisimple
    {𝕜 L G : Type*} [Field 𝕜] [CharZero 𝕜]
    [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L]
    [LieRing G] [LieAlgebra 𝕜 G] [FiniteDimensional 𝕜 G] [HasTrivialRadical 𝕜 G]
    (π : L →ₗ⁅𝕜⁆ G) (hπ : Function.Surjective π) :
    ∃ s : G →ₗ⁅𝕜⁆ L, π.comp s = LieHom.id := by
  let R := radical 𝕜 L
  let I := R.map π
  let πR : R →ₗ⁅𝕜⁆ I :=
    { toLinearMap := ((π.comp R.incl : R →ₗ⁅𝕜⁆ G) : R →ₗ[𝕜] G).codRestrict
        I.toSubmodule fun x => LieIdeal.mem_map (f := π) x.property
      map_lie' := fun {x y} => Subtype.ext (π.map_lie (x : L) (y : L)) }
  have hπR : Function.Surjective πR := by
    intro y
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective (f := π) hπ y.property
    exact ⟨x, Subtype.ext hx⟩
  have hR : R ≤ π.ker := by
    have hI := (LieIdeal.solvable_iff_le_radical 𝕜 G I).mp hπR.lieAlgebra_isSolvable
    rw [radical_eq_bot] at hI
    exact LieIdeal.map_eq_bot_iff.mp (le_bot_iff.mp hI)
  obtain ⟨S, hS⟩ := TauCeti.exists_leviComplement 𝕜 L
  let πS := π.comp S.incl
  have hπS : Function.Surjective πS := by
    intro y
    obtain ⟨z, rfl⟩ := hπ y
    have hz : z ∈ R.toSubmodule ⊔ S.toSubmodule := by
      rw [hS.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨x, hx, u, hu, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨⟨u, hu⟩, by simp [πS, LieHom.mem_ker.mp (hR hx)]⟩
  let : IsKilling 𝕜 S := isKilling_of_equiv (R.quotientEquivOfIsCompl S hS)
  let J := πS.ker.killingCompl.toLieSubalgebra
  have hJ : IsCompl πS.ker.toSubmodule J.toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.mpr πS.ker.isCompl_killingCompl
  let e := πS.ker.quotientEquivOfIsCompl J hJ
  let q := πS.quotKerEquivOfSurjective hπS
  let s := S.incl.comp (J.incl.comp (e.toLieHom.comp q.symm.toLieHom))
  refine ⟨s, LieHom.ext fun y => ?_⟩
  change πS (↑(e (q.symm y)) : S) = y
  calc
    _ = q (LieSubmodule.Quotient.mk (↑(e (q.symm y)) : S)) :=
      (LieHom.quotKerEquivOfSurjective_apply_mk πS hπS _).symm
    _ = q (e.symm (e (q.symm y))) := congrArg q
      (LieIdeal.quotientEquivOfIsCompl_symm_apply πS.ker J hJ _).symm
    _ = y := by simp

/-- A Lie homomorphism from a finite-dimensional semisimple algebra with abelian image
vanishes. In particular, traces of semisimple matrix representations vanish. -/
theorem lieHom_eq_zero_of_isAbelian_image
    {𝕜 L M : Type*} [Field 𝕜] [CharZero 𝕜]
    [LieRing L] [LieAlgebra 𝕜 L] [FiniteDimensional 𝕜 L] [HasTrivialRadical 𝕜 L]
    [LieRing M] [LieAlgebra 𝕜 M] (f : L →ₗ⁅𝕜⁆ M)
    (h : ∀ x y : L, ⁅f x, f y⁆ = 0) : f = 0 := by
  let J := f.ker.killingCompl
  have hJ : IsCompl f.ker J := f.ker.isCompl_killingCompl
  let : IsLieAbelian J := ⟨fun x y => Subtype.ext <| by
    have hk : (⁅(x : L), (y : L)⁆ : L) ∈ f.ker := by rw [LieHom.mem_ker, f.map_lie, h]
    have hj : (⁅(x : L), (y : L)⁆ : L) ∈ J := J.lie_mem y.property
    have hb : (⁅(x : L), (y : L)⁆ : L) ∈ (⊥ : LieIdeal 𝕜 L) := by
      rw [← hJ.disjoint.eq_bot]
      exact ⟨hk, hj⟩
    simpa using hb⟩
  have hbot : J = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable J
  have hker : f.ker = ⊤ := by simpa [hbot] using hJ.codisjoint.eq_top
  ext x
  exact LieHom.mem_ker.mp (hker ▸ LieSubmodule.mem_top x)

end FiniteMemory
