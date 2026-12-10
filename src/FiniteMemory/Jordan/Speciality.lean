module

public import FiniteMemory.Jordan.Native
public import GeneralEJAClassifiedTables

/-! The classification in the `albert-sequential-measurements` dependency, expressed as an
equivalence between speciality, the absence of the Albert factor and finite Hermitian
embeddability. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

def IsAlbert : Prop :=
  ∃ e : E ≃ₗ[ℝ] Albert, e J.unit = albertUnit ∧
    ∀ x y, e (J.product.product x y) = jordanMul (e x) (e y)

theorem isAlbert_iff_hasAlbertIdeal (hJ : J.IsSimple) : J.IsAlbert ↔ Nonempty J.product.AlbertIdeal := by
  constructor
  · rintro ⟨e, heu, he⟩
    let e₀ : (⊤ : Submodule ℝ E) ≃ₗ[ℝ] E := Submodule.topEquiv
    have htop : J.product.IsJordanIdeal (⊤ : Submodule ℝ E) := fun _ _ _ => Submodule.mem_top
    refine ⟨⟨⊤, htop, e₀.trans e, ?_, ?_⟩⟩
    · intro x y
      exact he x.val y.val
    · change e (J.product.idealUnit ⊤) = _
      have h : J.product.idealUnit (⊤ : Submodule ℝ E) = J.unit := by
        exact (Submodule.starProjection_eq_self_iff).mpr Submodule.mem_top
      rw [h, heu]
  · rintro ⟨I⟩
    have htop : I.carrier = ⊤ := by
      rcases hJ.2 I.carrier I.isIdeal with h | h
      · exfalso
        have : Subsingleton I.carrier := h.symm ▸ inferInstanceAs (Subsingleton (⊥ : Submodule ℝ E))
        have he := I.identify.surjective albertUnit
        obtain ⟨x, hx⟩ := he
        rw [Subsingleton.elim x 0, map_zero] at hx
        exact zero_ne_one (congrArg (fun x : Albert => x.1 0) hx)
      · exact h
    let f : E ≃ₗ[ℝ] I.carrier :=
      { toFun := fun x => ⟨x, htop.symm ▸ Submodule.mem_top⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    refine ⟨f.trans I.identify, ?_, ?_⟩
    · change I.identify (f J.unit) = albertUnit
      rw [← I.unit]
      congr 1
      apply Subtype.ext
      change J.unit = J.product.idealUnit I.carrier
      rw [htop]
      exact ((Submodule.starProjection_eq_self_iff).mpr Submodule.mem_top).symm
    · intro x y
      exact I.product (f x) (f y)

theorem finiteHermitianEmbedding_iff_not_isAlbert (hJ : J.IsSimple) :
    (∃ d, Nonempty (FaithfulHermitianJordanEmbedding J.product d)) ↔ ¬ J.IsAlbert := by
  rw [J.isAlbert_iff_hasAlbertIdeal hJ]
  constructor
  · intro h
    apply J.product.not_albertIdeal_of_associativeJordanEmbedding_native J.associative_inner
    exact (J.product.finiteHermitianEmbedding_iff_associativeJordanEmbedding_native J.associative_inner).mp h
  · exact J.product.finiteHermitianEmbedding_of_no_albertIdeal_native J.associative_inner

theorem special_iff_not_isAlbert (hJ : J.IsSimple) :
    J.product.HasAssociativeJordanEmbedding ↔ ¬ J.IsAlbert :=
  (J.product.finiteHermitianEmbedding_iff_associativeJordanEmbedding_native J.associative_inner).symm.trans
    (J.finiteHermitianEmbedding_iff_not_isAlbert hJ)

theorem eq_trace_smul_unit_of_rank_one (hr : J.rank = 1) (x : E) : x = J.trace x • J.unit := by
  have h := J.spectral_resolution_at_rank x
  rw [hr] at h
  obtain ⟨F, a, hx⟩ := h
  have hu := F.sum_eq_unit
  rw [Fin.sum_univ_one] at hu
  rw [hx, Fin.sum_univ_one, hu, map_smul, J.trace_unit, hr, Nat.cast_one, smul_eq_mul, mul_one]

def rankOneCoordinates (hr : J.rank = 1) : E ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective J.trace ⟨fun x y h => by
    rw [J.eq_trace_smul_unit_of_rank_one hr x, J.eq_trace_smul_unit_of_rank_one hr y, h],
    fun r => ⟨r • J.unit, by rw [map_smul, J.trace_unit, hr, Nat.cast_one, smul_eq_mul, mul_one]⟩⟩

theorem rankOneCoordinates_unit (hr : J.rank = 1) : J.rankOneCoordinates hr J.unit = 1 := by
  change J.trace J.unit = 1
  rw [J.trace_unit, hr, Nat.cast_one]

theorem rankOneCoordinates_product (hr : J.rank = 1) (x y : E) :
    J.rankOneCoordinates hr (J.product.product x y) = J.rankOneCoordinates hr x * J.rankOneCoordinates hr y := by
  change J.trace (J.product.product x y) = J.trace x * J.trace y
  have he : J.product.product x y = (J.trace x * J.trace y) • J.unit := by
    conv_lhs => rw [J.eq_trace_smul_unit_of_rank_one hr x, J.eq_trace_smul_unit_of_rank_one hr y]
    simp only [map_smul, LinearMap.smul_apply, J.product.unit_left, smul_smul]
    rw [mul_comm]
  rw [he, map_smul, J.trace_unit, hr, Nat.cast_one, smul_eq_mul, mul_one]

end FiniteMemory.Jordan.EuclideanJordanData
