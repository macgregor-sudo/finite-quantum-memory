/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Stationary.Averaging
public import FiniteMemory.Stationary.ConnectedRealization
public import FiniteMemory.Stationary.FaceSpan
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.EuclideanJordanData

open AlbertSequential Module Tools

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (J : EuclideanJordanData E)
variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] {p : WordLaw A} (L : LinearModel p E)

private theorem trace_pos_of_nonzero_cone {z : E} (hz : z ∈ J.cone) (h0 : z ≠ 0) : 0 < J.trace z := by
  obtain ⟨w, rfl⟩ := hz
  apply J.traceForm_self_pos
  intro h
  exact h0 (by simp [h])

private theorem smul_mem_interiorCone {z : E} (hz : z ∈ J.interiorCone) {r : ℝ} (hr : 0 < r) :
    r • z ∈ J.interiorCone := by
  obtain ⟨n, F, a, he⟩ := J.spectral_resolution z
  change z = F.diagonal a at he
  have h : r • F.diagonal a = F.diagonal (fun i => r * a i) := by
    simp only [Frame.diagonal, Finset.smul_sum, smul_smul]
  rw [he, h, Frame.diagonal_mem_interiorCone_iff]
  exact fun i => mul_pos hr ((Frame.diagonal_mem_interiorCone_iff J F a).mp (he ▸ hz) i)

theorem fixed_eq_smul_of_interior_fixed (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (hdense : L.DenseWordUnitsIn b J.coneGroup)
    (hpos : ∀ a : A, Set.MapsTo (L.letter a) J.cone J.cone)
    {z : E} (hz : z ∈ J.interiorCone) (hzfix : L.letterSum z = z)
    {y : E} (hyfix : L.letterSum y = y) : ∃ t : ℝ, y = t • z := by
  obtain ⟨h, hh⟩ := J.exists_multiplication_exp_unit z hz
  let g := expEndUnit (J.product.product h)
  have hg : g ∈ J.openConeAutomorphisms := J.exp_multiplication_openConeAutomorphism h
  have hgz : g.val J.unit = z := by simpa only [g, coe_expEndUnit] using hh
  let x := (g⁻¹).val y
  have hgx : g.val x = y := by
    change (g.val * (g⁻¹).val) y = y
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq_self]
  obtain ⟨F, a, hx⟩ := J.spectral_resolution_at_rank x
  change x = F.diagonal a at hx
  let : Nonempty (Fin J.rank) := ⟨⟨0, rank_pos_of_simple hJ⟩⟩
  obtain ⟨i, hi⟩ := Set.exists_lower_bound_image (Set.univ : Set (Fin J.rank)) a (Set.toFinite _)
  let w := F.diagonal (fun j => a j - a i)
  have hweq : w = x - a i • J.unit := by
    rw [hx, ← F.diagonal_one]
    simp only [w, Frame.diagonal, Finset.smul_sum, smul_smul, mul_one,
      ← Finset.sum_sub_distrib, sub_smul]
  have hwpos : w ∈ J.cone := (Frame.diagonal_mem_cone_iff J F _).mpr
    (fun j => sub_nonneg.mpr (hi j (Set.mem_univ _)))
  have hwn : w ∉ J.interiorCone := by
    intro h₁
    have h₂ := (Frame.diagonal_mem_interiorCone_iff J F _).mp h₁ i
    exact (lt_irrefl (0 : ℝ)) (by simpa only [sub_self] using h₂)
  have he : g.val w = y - a i • z := by rw [hweq, map_sub, map_smul, hgx, hgz]
  have hw₁ : y - a i • z ∈ J.cone := he ▸ (J.mem_openConeAutomorphisms_iff_cone.mp hg w).mpr hwpos
  have hw₂ : y - a i • z ∉ J.interiorCone := by
    rw [← he]
    exact fun h₁ => hwn (hg w |>.mp h₁)
  have hwfix : L.letterSum (y - a i • z) = y - a i • z := by rw [map_sub, map_smul, hyfix, hzfix]
  refine ⟨a i, sub_eq_zero.mp ?_⟩
  by_contra h0
  exact hw₂ (J.positive_fixed_mem_interior L hJ b hdense hpos hw₁ h0 hwfix)

/-- Both fixed data lie in the same sign of the interior of the canonical cone. -/
theorem exists_common_interior_sign (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (hdense : L.DenseWordUnitsIn b J.coneGroup)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hm : L.Minimal) (hN : L.Normalized) (hS : L.Stationary) :
    ∃ (s : ℝ) (u : E), (s = 1 ∨ s = -1) ∧ s • L.start ∈ J.interiorCone ∧
      u ∈ J.interiorCone ∧ ∀ x, s * L.readout x = J.traceForm u x := by
  let T := L.letterSum
  have hpos := J.letter_mapsTo_cone L hLetters
  have hT := J.letterSum_mapsTo_cone L hpos
  obtain ⟨K, hK⟩ := L.letterSum_powerBound hN hm
  have hOrbit (x : E) (hx : x ∈ J.cone) : ∃ y ∈ J.cone, T y = y ∧ L.readout y = L.readout x := by
    apply exists_cone_fixed_of_bounded_orbit T J.coneSubmodule J.cone_closed hT L.readout
      (L.readout_letterSum hN) hx (K := K * ‖x‖)
    intro n
    let S := End.toContinuousLinearMap (𝕜 := ℝ) E (L.letterSum ^ n)
    exact (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))
  have hsome : ∃ x ∈ J.cone, L.readout x ≠ 0 := by
    by_contra! hz
    have hle : Submodule.span ℝ J.cone ≤ L.readout.ker :=
      Submodule.span_le.mpr fun x hx => LinearMap.mem_ker.mpr (hz x hx)
    change Submodule.span ℝ J.product.squareCone ≤ L.readout.ker at hle
    rw [J.product.span_squareCone] at hle
    have ha := LinearMap.mem_ker.mp (hle (Submodule.mem_top : L.start ∈ (⊤ : Submodule ℝ E)))
    rw [L.readout_start] at ha
    exact one_ne_zero ha
  obtain ⟨x₀, hx₀, hread₀⟩ := hsome
  obtain ⟨z, hz, hzfix, hzeval⟩ := hOrbit x₀ hx₀
  have hzn : L.readout z ≠ 0 := hzeval ▸ hread₀
  have hz0 : z ≠ 0 := fun h => hzn (by rw [h, map_zero])
  have hzint := J.positive_fixed_mem_interior L hJ b hdense hpos hz hz0 hzfix
  have hfixed (y : E) (hy : T y = y) : ∃ r : ℝ, y = r • z :=
    J.fixed_eq_smul_of_interior_fixed L hJ b hdense hpos hzint hzfix hy
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * L.readout z := by
    rcases lt_or_gt_of_ne hzn with hn | hp
    · exact ⟨-1, Or.inr rfl, by simpa using neg_pos.mpr hn⟩
    · exact ⟨1, Or.inl rfl, by simpa using hp⟩
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  let f : Module.Dual ℝ E := s • L.readout
  have hf_apply (x : E) : f x = s * L.readout x := rfl
  have hfp (x : E) (hx : x ∈ J.cone) : 0 ≤ f x := by
    obtain ⟨y, hy, hyfix, hey⟩ := hOrbit x hx
    obtain ⟨t, ht⟩ := hfixed y hyfix
    have htr := J.trace_nonnegative_of_cone hy
    rw [ht, map_smul, smul_eq_mul] at htr
    have ht0 : 0 ≤ t := nonneg_of_mul_nonneg_left htr (J.trace_pos_of_nonzero_cone hz hz0)
    rw [hf_apply, ← hey, ht, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_nonneg ht0 hsz.le
  have hfpos (x : E) (hx : x ∈ J.cone) (h0 : x ≠ 0) : 0 < f x := by
    refine (hfp x hx).lt_of_ne ?_
    intro he
    let S : Set E := {x | x ∈ J.cone ∧ f x = 0}
    have hspan : Submodule.span ℝ S = ⊤ := by
      apply J.span_eq_top_of_positive_letter_invariant L hJ b hdense S (fun _ h => h.1)
      · intro h
        have h' : x ∈ Submodule.span ℝ S := Submodule.subset_span ⟨hx, he.symm⟩
        rw [h, Submodule.mem_bot] at h'
        exact h0 h'
      · intro a y hy
        have hs : f (L.letterSum y) = f y := by rw [hf_apply, hf_apply, L.readout_letterSum hN]
        rw [L.letterSum_apply, map_sum, hy.2] at hs
        exact ⟨hpos a hy.1, (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hfp _ (hpos j hy.1))).mp
          hs a (Finset.mem_univ _)⟩
    have hker : Submodule.span ℝ S ≤ f.ker := Submodule.span_le.mpr fun y hy => LinearMap.mem_ker.mpr hy.2
    have hzker : z ∈ f.ker := hker (hspan.symm ▸ Submodule.mem_top)
    exact hsz.ne' (LinearMap.mem_ker.mp hzker)
  let u := (J.traceBilinForm.toDual J.traceBilinForm_nondegenerate).symm f
  have huEval (x : E) : J.traceForm u x = f x := by
    change J.traceBilinForm ((J.traceBilinForm.toDual J.traceBilinForm_nondegenerate).symm f) x = f x
    exact LinearMap.BilinForm.apply_toDual_symm_apply f x
  have hu : u ∈ J.interiorCone := J.interiorCone_of_strict_pairing (fun y hy hy0 => by
    rw [J.traceForm_comm, huEval]
    exact hfpos y hy hy0)
  obtain ⟨c, hc⟩ := hfixed L.start (by rw [L.letterSum_apply]; exact hS)
  have hsc : 0 < s * c := by
    have hEval := L.readout_start
    rw [hc, map_smul, smul_eq_mul] at hEval
    have hmul : (s * c) * (s * L.readout z) = 1 := by
      calc
        _ = (s * s) * (c * L.readout z) := by ring
        _ = 1 := by rw [hs2, hEval, one_mul]
    exact pos_of_mul_pos_left (hmul ▸ zero_lt_one) hsz.le
  have hstart : s • L.start ∈ J.interiorCone := by
    rw [hc, smul_smul]
    exact J.smul_mem_interiorCone hzint hsc
  exact ⟨s, u, hs, hstart, hu, fun y => (hf_apply y).symm.trans (huEval y).symm⟩

/-- A Jordan representation (faithful and unital, by Hermitian matrices) gives a normalized
stationary CP realization of the same function on words, of dimension equal to its size. -/
theorem exists_normalized_stationary_of_dense_embedding {d : ℕ}
    (j : FaithfulHermitianJordanEmbedding J.product d) (hJ : J.IsSimple) (b : Basis ι ℝ E)
    (hdense : L.DenseWordUnitsIn b J.coneGroup)
    (hLetters : ∀ a, ∃ (c : ℝ) (g : (End ℝ E)ˣ), 0 < c ∧ g ∈ J.coneGroup ∧ L.letter a = c • g.val)
    (hm : L.Minimal) (hN : p.Normalized) (hS : p.Stationary) :
    ∃ Q : CPRealization p d, Q.Normalized ∧ Q.Stationary := by
  have hn := (L.normalized_iff hm.1).mp hN
  have hst := (L.stationary_iff hm.2).mp hS
  obtain ⟨s, u, hs, hstart, hu, hread⟩ := J.exists_common_interior_sign L hJ b hdense hLetters hm hn hst
  have hs2 : s * s = 1 := by rcases hs with hs | hs <;> rw [hs] <;> norm_num
  let L' : LinearModel p E := {
    letter := L.letter
    start := s • L.start
    readout := s • L.readout
    eval := fun w => by
      change s * L.readout (L.wordMap w (s • L.start)) = p w
      simp only [map_smul, smul_eq_mul, ← mul_assoc, hs2, one_mul, L.eval] }
  have hN' : L'.Normalized := by
    apply LinearMap.ext
    intro x
    change (∑ a, (s • L.readout).comp (L.letter a)) x = (s • L.readout) x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, ← map_sum, ← L.letterSum_apply, L.readout_letterSum hn]
  have hS' : L'.Stationary := by
    change (∑ a, L.letter a (s • L.start)) = s • L.start
    change (∑ a, L.letter a L.start) = L.start at hst
    simp only [map_smul, ← Finset.smul_sum, hst]
  exact exists_normalized_stationary_of_connected_embedding (L := L') j hJ hLetters hu
    (interior_subset hstart) hread hN' hS'

end FiniteMemory.Jordan.EuclideanJordanData
