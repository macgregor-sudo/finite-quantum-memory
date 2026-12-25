module

public import FiniteMemory.Jordan.SpinLower
public import SpinFactorTables

/-! The rank and the lower bound for the least size, from the genuine spin-factor product,
with no additional Jordan rank premise. -/

@[expose] public section
noncomputable section

open Module
open scoped InnerProductSpace BigOperators Topology

namespace AlbertSequential.SpinFactorCoordinates

open FiniteMemory.Jordan

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : EuclideanJordanData E}
  (S : SpinFactorCoordinates J.product W)

include S

local notation "L" => J.product.product

private theorem unit_not_atom [Nontrivial W] : ¬ J.IsAtom J.unit := by
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  let v := ‖u‖⁻¹ • u
  have huv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, huv, one_pow]
  let p := S.coordinates.symm ((1 / 2 : ℝ), (1 / 2 : ℝ) • v)
  let q := S.coordinates.symm ((1 / 2 : ℝ), -((1 / 2 : ℝ) • v))
  have hp : S.coordinates p = ((1 / 2 : ℝ), (1 / 2 : ℝ) • v) := S.coordinates.apply_symm_apply _
  have hq : S.coordinates q = ((1 / 2 : ℝ), -((1 / 2 : ℝ) • v)) := S.coordinates.apply_symm_apply _
  have hp2 : L p p = p := by
    apply S.coordinates.injective
    simp only [S.product, hp, real_inner_smul_left, real_inner_smul_right, hv]
    congr 1
    · norm_num
    · module
  have hq2 : L q q = q := by
    apply S.coordinates.injective
    simp only [S.product, hq, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right, hv]
    congr 1
    · norm_num
    · module
  have hpq : L p q = 0 := by
    apply S.coordinates.injective
    simp only [S.product, hp, hq, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      hv, map_zero]
    apply Prod.ext
    · norm_num
    · change (1 / 2 : ℝ) • -((1 / 2 : ℝ) • v) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • v) = 0
      module
  have hsum : p + q = J.unit := by
    apply S.coordinates.injective
    rw [map_add, hp, hq, S.unit]
    apply Prod.ext
    · norm_num
    · change (1 / 2 : ℝ) • v + -((1 / 2 : ℝ) • v) = 0
      abel
  intro h
  rcases h.2.2 p q hp2 hq2 hpq hsum with hz | hz
  · have hh := congrArg (fun y => (S.coordinates y).1) hz
    rw [hp, map_zero] at hh
    norm_num at hh
  · have hh := congrArg (fun y => (S.coordinates y).1) hz
    rw [hq, map_zero] at hh
    norm_num at hh

theorem rank_eq_two [Nontrivial W] : J.rank = 2 := by
  have hscalar {x : E} (hx : J.IsAtom x) : (S.coordinates x).1 = 1 / 2 := by
    have hx2 := S.product x x
    rw [hx.1] at hx2
    have ha := congrArg Prod.fst hx2
    have hv := congrArg Prod.snd hx2
    let a := (S.coordinates x).1
    let v := (S.coordinates x).2
    change a = a * a + ⟪v, v⟫_ℝ at ha
    change v = a • v + a • v at hv
    have hv0 : v ≠ 0 := by
      intro hz
      rw [hz, inner_zero_left, add_zero] at ha
      have ha' : IsIdempotentElem a := ha.symm
      rcases ha'.eq_zero_or_one with h0 | h1
      · apply hx.2.1
        apply S.coordinates.injective
        rw [map_zero]
        exact Prod.ext h0 hz
      · apply S.unit_not_atom
        have hh : x = J.unit := S.coordinates.injective ((Prod.ext h1 hz).trans S.unit.symm)
        exact hh ▸ hx
    have he : (1 : ℝ) • v = (a + a) • v := by rw [add_smul, one_smul, ← hv]
    have hh := smul_left_injective ℝ hv0 he
    linarith
  obtain ⟨F₀⟩ := Classical.choose_spec J.exists_frame
  let F : J.Frame J.rank := F₀
  have he := congrArg (fun x => (S.coordinates x).1) F.sum_eq_unit
  let a : E →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ W).comp S.coordinates.toLinearMap
  change a (∑ i, F.atom i) = a J.unit at he
  rw [map_sum] at he
  have ha (i : Fin J.rank) : a (F.atom i) = 1 / 2 := hscalar (F.isAtom i)
  have hu : a J.unit = 1 := congrArg Prod.fst S.unit
  have hsum : (∑ _ : Fin J.rank, (1 / 2 : ℝ)) = 1 := by
    calc
      _ = ∑ i : Fin J.rank, a (F.atom i) := Finset.sum_congr rfl fun i _ => (ha i).symm
      _ = 1 := he.trans hu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h : (J.rank : ℝ) = 2 := by linarith
  exact_mod_cast h

theorem carrier_finrank [FiniteDimensional ℝ W] : finrank ℝ E = 1 + finrank ℝ W := by
  rw [S.coordinates.finrank_eq, Module.finrank_prod, finrank_self]

theorem embedding_dim_lower [FiniteDimensional ℝ W] {d : ℕ} (hW : 0 < finrank ℝ W)
    (hJ : J.IsSimple) (e : FaithfulHermitianJordanEmbedding J.product d) :
    2 ^ (finrank ℝ W / 2) ≤ d := by
  let : Nontrivial W := finrank_pos_iff.mp hW
  have h := EuclideanJordanData.spin_embedding_dim_lower e hJ S.rank_eq_two
  simpa only [S.carrier_finrank, Nat.add_comm 1, Nat.add_sub_cancel] using h

/-- The cone of squares of the spin factor is the closed Lorentz cone in these coordinates. -/
theorem mem_cone_iff_norm_le (x : E) :
    x ∈ J.cone ↔ ‖(S.coordinates x).2‖ ≤ (S.coordinates x).1 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [S.product, real_inner_self_eq_norm_sq]
    let a := (S.coordinates y).1
    let u := (S.coordinates y).2
    change ‖a • u + a • u‖ ≤ a * a + ‖u‖ ^ 2
    rw [← add_smul, norm_smul, Real.norm_eq_abs, ← two_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (|a| - ‖u‖), sq_abs a]
  · intro hx
    let a := (S.coordinates x).1
    let u := (S.coordinates x).2
    change ‖u‖ ≤ a at hx
    by_cases hu : u = 0
    · have ha : 0 ≤ a := by simpa [hu] using hx
      let y := S.coordinates.symm (Real.sqrt a, 0)
      refine ⟨y, S.coordinates.injective ?_⟩
      have hy : S.coordinates y = (Real.sqrt a, (0 : W)) := S.coordinates.apply_symm_apply _
      rw [S.product, hy, inner_zero_left, smul_zero, zero_add, add_zero, Real.mul_self_sqrt ha]
      exact Prod.ext rfl hu
    · let r := ‖u‖
      have hr : 0 < r := norm_pos_iff.mpr hu
      have hap : 0 ≤ a + r := add_nonneg ((norm_nonneg u).trans hx) hr.le
      have ham : 0 ≤ a - r := sub_nonneg.mpr hx
      let v := r⁻¹ • u
      have hvr : r • v = u := by
        change r • (r⁻¹ • u) = u
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      have hv : ⟪v, v⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hr.le)]
        change (r⁻¹ * r) ^ 2 = 1
        rw [inv_mul_cancel₀ hr.ne', one_pow]
      let p := Real.sqrt (a + r)
      let q := Real.sqrt (a - r)
      let s := (p + q) / 2
      let t := (p - q) / 2
      let y := S.coordinates.symm (s, t • v)
      have hy : S.coordinates y = (s, t • v) := S.coordinates.apply_symm_apply _
      have hp : p ^ 2 = a + r := Real.sq_sqrt hap
      have hq : q ^ 2 = a - r := Real.sq_sqrt ham
      refine ⟨y, S.coordinates.injective ?_⟩
      rw [S.product, hy, real_inner_smul_left, real_inner_smul_right, hv]
      apply Prod.ext
      · change a = s * s + t * (t * 1)
        dsimp only [s, t]
        nlinarith [hp, hq]
      · symm
        change s • (t • v) + s • (t • v) = u
        rw [smul_smul, ← add_smul, show s * t + s * t = r by
          dsimp only [s, t]
          nlinarith [hp, hq], hvr]

/-- The interior of the cone of squares of the spin factor is the open Lorentz cone. -/
theorem mem_interiorCone_iff_norm_lt [FiniteDimensional ℝ W] (x : E) :
    x ∈ J.interiorCone ↔ ‖(S.coordinates x).2‖ < (S.coordinates x).1 := by
  constructor
  · intro hx
    let a := (S.coordinates x).1
    let u := (S.coordinates x).2
    let f (s : ℝ) := S.coordinates.symm (a - s, u)
    have hf : Continuous f := S.coordinates.symm.continuous_of_finiteDimensional.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hzero : f 0 = x := by simp [f, a, u]
    have hnear : f ⁻¹' J.interiorCone ∈ 𝓝 (0 : ℝ) :=
      hf.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hzero.symm ▸ hx))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    have hδh : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hδ).le]
      linarith
    have h := (S.mem_cone_iff_norm_le (f (δ / 2))).mp (interior_subset (hball hδh))
    change ‖(S.coordinates (S.coordinates.symm (a - δ / 2, u))).2‖ ≤ _ at h
    rw [S.coordinates.apply_symm_apply] at h
    change ‖u‖ ≤ a - δ / 2 at h
    change ‖u‖ < a
    linarith
  · intro hx
    let K : Set E := {y | ‖(S.coordinates y).2‖ < (S.coordinates y).1}
    have hK : IsOpen K := isOpen_lt
      ((continuous_snd.comp S.coordinates.continuous_of_finiteDimensional).norm)
      (continuous_fst.comp S.coordinates.continuous_of_finiteDimensional)
    have hsub : K ⊆ J.cone := fun y hy => (S.mem_cone_iff_norm_le y).mpr (le_of_lt hy)
    exact (interior_maximal hsub hK) hx

end AlbertSequential.SpinFactorCoordinates
