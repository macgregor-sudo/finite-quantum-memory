/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Semigroup

@[expose] public section

namespace FiniteMemory

section CompactEndomorphisms

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

noncomputable def endomorphismRank (T : E →L[𝕜] E) : ℕ := Module.finrank 𝕜 T.toLinearMap.range

omit [FiniteDimensional 𝕜 E] in
/-- The principal right ideal of any element of a compact endomorphism monoid contains an
idempotent whose range is contained in the range of that element. -/
theorem exists_idempotent_range_le (K : Submonoid (E →L[𝕜] E))
    (hK : IsCompact (K : Set (E →L[𝕜] E))) {L : E →L[𝕜] E} (hL : L ∈ K) :
    ∃ P ∈ K, P * P = P ∧ P.toLinearMap.range ≤ L.toLinearMap.range := by
  let I := (fun T : E →L[𝕜] E => L * T) '' (K : Set (E →L[𝕜] E))
  have hn : I.Nonempty := ⟨L * 1, 1, K.one_mem, rfl⟩
  have hc : IsCompact I := hK.image (continuous_const.mul continuous_id)
  have hm : ∀ X ∈ I, ∀ Y ∈ I, X * Y ∈ I := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact ⟨X * L * Y, K.mul_mem (K.mul_mem hX hL) hY, by simp [mul_assoc]⟩
  obtain ⟨P, ⟨T, hT, rfl⟩, hP⟩ :=
    exists_idempotent_in_compact_subsemigroup (fun a => continuous_id.mul continuous_const)
      I hn hc hm
  exact ⟨L * T, K.mul_mem hL hT, hP, LinearMap.range_comp_le_range _ _⟩

theorem exists_leastRank_idempotent (K : Submonoid (E →L[𝕜] E))
    (hK : IsCompact (K : Set (E →L[𝕜] E))) :
    ∃ P ∈ K, P * P = P ∧ ∀ T ∈ K, endomorphismRank P ≤ endomorphismRank T := by
  classical
  let ranks := endomorphismRank '' (K : Set (E →L[𝕜] E))
  have hn : ∃ n, n ∈ ranks := ⟨endomorphismRank (1 : E →L[𝕜] E), 1, K.one_mem, rfl⟩
  obtain ⟨L, hL, hmin⟩ := Nat.find_spec hn
  obtain ⟨P, hP, hPP, hPL⟩ := exists_idempotent_range_le K hK hL
  refine ⟨P, hP, hPP, fun T hT => ?_⟩
  calc
    endomorphismRank P ≤ endomorphismRank L := Submodule.finrank_mono hPL
    _ = Nat.find hn := hmin
    _ ≤ endomorphismRank T := Nat.find_min' hn ⟨T, hT, rfl⟩

def sandwich (K : Set (E →L[𝕜] E)) (P : E →L[𝕜] E) : Set (E →L[𝕜] E) :=
  (fun T => P * T * P) '' K

/-- For an idempotent `P` of least rank in a compact monoid `K`, the set `PKP` is a compact group
with identity `P`. -/
theorem leastRank_sandwich_group (K : Submonoid (E →L[𝕜] E))
    (hK : IsCompact (K : Set (E →L[𝕜] E))) {P : E →L[𝕜] E}
    (hP : P ∈ K) (hPP : P * P = P)
    (hRank : ∀ T ∈ K, endomorphismRank P ≤ endomorphismRank T) :
    IsCompact (sandwich (K : Set (E →L[𝕜] E)) P) ∧
    P ∈ sandwich (K : Set (E →L[𝕜] E)) P ∧
    (∀ X ∈ sandwich (K : Set (E →L[𝕜] E)) P, P * X = X ∧ X * P = X) ∧
    (∀ X ∈ sandwich (K : Set (E →L[𝕜] E)) P,
      ∀ Y ∈ sandwich (K : Set (E →L[𝕜] E)) P, X * Y ∈ sandwich (K : Set (E →L[𝕜] E)) P) ∧
    (∀ X ∈ sandwich (K : Set (E →L[𝕜] E)) P,
      ∃ Y ∈ sandwich (K : Set (E →L[𝕜] E)) P, X * Y = P ∧ Y * X = P) := by
  let S := sandwich (K : Set (E →L[𝕜] E)) P
  have hS : IsCompact S := hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hPS : P ∈ S := ⟨1, K.one_mem, by simp [hPP]⟩
  have hId : ∀ X ∈ S, P * X = X ∧ X * P = X := by
    rintro _ ⟨X, hX, rfl⟩
    change P * (P * X * P) = P * X * P ∧ (P * X * P) * P = P * X * P
    constructor
    · rw [← mul_assoc, ← mul_assoc, hPP]
    · rw [mul_assoc (P * X) P P, hPP]
  have hMul : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact ⟨X * P * Y, K.mul_mem (K.mul_mem hX hP) hY, by
      simp only [mul_assoc, ← mul_assoc P P, hPP]⟩
  have hUnique : ∀ Q ∈ S, Q * Q = Q → Q = P := by
    rintro Q hQ hQQ
    have hQ' := hQ
    obtain ⟨T, hT, hTQ⟩ := hQ'
    change P * T * P = Q at hTQ
    have hQK : Q ∈ K := hTQ ▸ K.mul_mem (K.mul_mem hP hT) hP
    have hQP : Q.toLinearMap.range ≤ P.toLinearMap.range := by
      rw [← hTQ, mul_assoc]
      exact LinearMap.range_comp_le_range _ _
    have hr : Q.toLinearMap.range = P.toLinearMap.range :=
      Submodule.eq_of_le_of_finrank_le hQP (hRank Q hQK)
    have hFix (v : E) : Q (P v) = P v := by
      have hv : P v ∈ Q.toLinearMap.range := hr.symm ▸ LinearMap.mem_range_self P.toLinearMap v
      obtain ⟨w, hw⟩ := hv
      change Q w = P v at hw
      rw [← hw]
      exact congrArg (fun F : E →L[𝕜] E => F w) hQQ
    apply ContinuousLinearMap.ext
    intro x
    calc
      Q x = (Q * P) x := (congrArg (fun F : E →L[𝕜] E => F x) (hId Q hQ).2).symm
      _ = P x := hFix x
  refine ⟨hS, hPS, hId, hMul, fun X hX => ?_⟩
  let I := (fun Y => X * Y) '' S
  have hI : I.Nonempty := ⟨X * P, P, hPS, rfl⟩
  have hIC : IsCompact I := hS.image (continuous_const.mul continuous_id)
  have hIM : ∀ Y ∈ I, ∀ Z ∈ I, Y * Z ∈ I := by
    rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩
    exact ⟨Y * X * Z, hMul _ (hMul _ hY _ hX) _ hZ, by simp [mul_assoc]⟩
  obtain ⟨Q, ⟨Y, hY, rfl⟩, hQ⟩ :=
    exists_idempotent_in_compact_subsemigroup (fun a => continuous_id.mul continuous_const)
      I hI hIC hIM
  have hXY : X * Y = P := hUnique _ (hMul _ hX _ hY) hQ
  refine ⟨Y, hY, hXY, hUnique _ (hMul _ hY _ hX) ?_⟩
  calc
    (Y * X) * (Y * X) = Y * (X * Y) * X := by simp [mul_assoc]
    _ = Y * X := by rw [hXY, (hId Y hY).2]

end CompactEndomorphisms

end FiniteMemory
