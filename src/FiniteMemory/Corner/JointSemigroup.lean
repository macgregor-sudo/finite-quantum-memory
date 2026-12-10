/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Corner.NormBound
public import FiniteMemory.Core.Word
public import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace FiniteMemory

open Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem QuotientDatum.intertwines_one (D : QuotientDatum d V) : D.Intertwines 1 1 :=
  ⟨fun X => X.property, fun _ => rfl⟩

theorem QuotientDatum.intertwines_mul (D : QuotientDatum d V)
    {T U : MatrixMap d} {g h : V →L[ℝ] V} (hT : D.Intertwines T g) (hU : D.Intertwines U h) :
    D.Intertwines (T * U) (g * h) := by
  obtain ⟨hTR, hTq⟩ := hT
  obtain ⟨hUR, hUq⟩ := hU
  refine ⟨fun X => hTR ⟨U X, hUR X⟩, fun X => ?_⟩
  exact (hTq ⟨U X, hUR X⟩).trans (congrArg g (hUq X))

theorem QuotientDatum.intertwines_smul (D : QuotientDatum d V)
    {T : MatrixMap d} {g : V →L[ℝ] V} (hT : D.Intertwines T g) (c : ℝ) :
    D.Intertwines (c • T) (c • g) := by
  obtain ⟨hR, hq⟩ := hT
  refine ⟨fun X => D.R.smul_mem c (hR X), fun X => ?_⟩
  change D.q (c • (⟨T X, hR X⟩ : D.R)) = c • g (D.q X)
  rw [map_smul, hq]

theorem QuotientDatum.isClosed_intertwines (D : QuotientDatum d V) :
    IsClosed {p : MatrixMap d × (V →L[ℝ] V) | D.Intertwines p.1 p.2} := by
  obtain ⟨Q, hQ⟩ := D.q.exists_extend
  have hQapply (x : D.R) : Q x = D.q x := LinearMap.congr_fun hQ x
  have hEq : {p : MatrixMap d × (V →L[ℝ] V) | D.Intertwines p.1 p.2} =
      ⋂ X : D.R, {p | p.1 X ∈ D.R} ∩ {p | Q (p.1 X) = p.2 (D.q X)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hR, hq⟩ X
      exact ⟨hR X, (hQapply ⟨p.1 X, hR X⟩).trans (hq X)⟩
    · intro h
      refine ⟨fun X => (h X).1, fun X => ?_⟩
      exact (hQapply ⟨p.1 X, (h X).1⟩).symm.trans (h X).2
  rw [hEq]
  refine isClosed_iInter (fun X => IsClosed.inter ?_ ?_)
  · exact (Submodule.isClosed_of_finiteDimensional D.R).preimage (by fun_prop)
  · exact isClosed_eq (Q.continuous_of_finiteDimensional.comp (by fun_prop)) (by fun_prop)

variable [FiniteDimensional ℝ V]

namespace IntertwiningSemigroup

variable {D : QuotientDatum d V}

theorem isClosed_continuousProjection (P : IntertwiningSemigroup D) :
    IsClosed (Prod.snd '' (P.members : Set (MatrixMap d × (V →L[ℝ] V)))) := by
  let _ := FiniteDimensional.proper ℂ (MatrixMap d)
  apply isClosed_of_closure_subset
  intro g hg
  obtain ⟨gₙ, hgₙ, hglim⟩ := mem_closure_iff_seq_limit.mp hg
  choose z hz hz₂ using hgₙ
  let Tₙ (n : ℕ) := (z n).1
  have hTₙ (n : ℕ) : (Tₙ n, gₙ n) ∈ P.members := by
    have hy : z n ∈ P.members := hz n
    simpa only [Tₙ, ← hz₂ n, Prod.mk.eta] using hy
  let b (g : V →L[ℝ] V) := D.μ₀⁻¹ * D.u (g (D.q D.X₀))
  have hcont : Continuous b := by
    unfold b
    refine continuous_const.mul (D.u.continuous_of_finiteDimensional.comp ?_)
    fun_prop
  have hlim : Tendsto (fun n => b (gₙ n)) atTop (𝓝 (b g)) := hcont.continuousAt.tendsto.comp hglim
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
    (Metric.isBounded_range_of_tendsto _ hlim)
  have hball (n : ℕ) : Tₙ n ∈ Metric.closedBall 0 B := by
    have hn := P.norm_bound (hTₙ n)
    have hBn := hB ⟨n, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hBn ⊢
    exact hn.1.trans (hn.2.trans ((le_abs_self _).trans hBn))
  obtain ⟨T, _, φ, hφ, hTlim⟩ := (isCompact_closedBall (0 : MatrixMap d) B).tendsto_subseq hball
  have ht : Tendsto (fun n => (Tₙ (φ n), gₙ (φ n))) atTop (𝓝 (T, g)) :=
    hTlim.prodMk_nhds (hglim.comp hφ.tendsto_atTop)
  have hp := P.closed.mem_of_tendsto ht (Eventually.of_forall fun n => hTₙ (φ n))
  exact ⟨(T, g), hp, rfl⟩

end IntertwiningSemigroup

variable {A : Type*} {p : WordLaw A}

abbrev continuousEnd (g : Module.End ℝ V) : V →L[ℝ] V := LinearMap.toContinuousLinearMap g

def rescaledJointWords (T : A → MatrixMap d) (L : LinearModel p V) :
    Submonoid (MatrixMap d × (V →L[ℝ] V)) where
  carrier := {f | ∃ (c : ℝ) (w : List A), 0 < c ∧ f =
    (c • wordMap T w, c • continuousEnd (L.wordMap w))}
  one_mem' := ⟨1, [], zero_lt_one, by simp; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, v, hc, rfl⟩ ⟨c', w, hc', rfl⟩
    refine ⟨c * c', w ++ v, mul_pos hc hc', ?_⟩
    apply Prod.ext
    · change (c • wordMap T v) * (c' • wordMap T w) = (c * c') • wordMap T (w ++ v)
      ext1 X
      rw [wordMap_append]
      change c • wordMap T v (c' • wordMap T w X) = (c * c') • wordMap T v (wordMap T w X)
      rw [show wordMap T v (c' • wordMap T w X) = c' • wordMap T v (wordMap T w X) from
        ((wordMap T v).toLinearMap.restrictScalars ℝ).map_smul c' _, smul_smul]
    · change (c • continuousEnd (L.wordMap v)) * (c' • continuousEnd (L.wordMap w)) =
        (c * c') • continuousEnd (wordMap L.letter (w ++ v))
      rw [wordMap_append, smul_mul_assoc, mul_smul_comm, smul_smul]
      rfl

theorem exists_intertwiningSemigroup_of_letters (D : QuotientDatum d V) (T : A → MatrixMap d)
    (L : LinearModel p V) (hCP : ∀ a, IsCP (T a))
    (hLetters : ∀ a, D.Intertwines (T a) (continuousEnd (L.letter a))) :
    ∃ P : IntertwiningSemigroup D,
      P.members = (rescaledJointWords T L).topologicalClosure ∧ P.projected = L.closedWordSemigroup := by
  let J := rescaledJointWords T L
  have hwCP (w : List A) : IsCP (wordMap T w) := by
    induction w with
    | nil => exact IsCP.one
    | cons a w ih => exact ih.mul (hCP a)
  have hword (w : List A) : D.Intertwines (wordMap T w) (continuousEnd (L.wordMap w)) := by
    induction w with
    | nil => exact D.intertwines_one
    | cons a w ih => exact D.intertwines_mul ih (hLetters a)
  let P : IntertwiningSemigroup D := {
    members := J.topologicalClosure
    closed := isClosed_closure
    cp := by
      intro T g hz
      refine closure_minimal ?_ (IsCP.isClosed_set.preimage continuous_fst) hz
      rintro _ ⟨c, w, hc, rfl⟩
      exact (hwCP w).smul hc.le
    intertwines := by
      intro T g hz
      refine closure_minimal ?_ D.isClosed_intertwines hz
      rintro _ ⟨c, w, hc, rfl⟩
      exact D.intertwines_smul (hword w) c }
  refine ⟨P, rfl, ?_⟩
  have hj : Prod.snd '' (J : Set (MatrixMap d × (V →L[ℝ] V))) =
      (L.rescaledWords.map (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).toMonoidHom :
        Set (V →L[ℝ] V)) := by
    ext g
    constructor
    · rintro ⟨z, ⟨c, w, hc, rfl⟩, rfl⟩
      exact ⟨c • L.wordMap w, ⟨c, w, hc, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨c, w, hc, rfl⟩, rfl⟩
      exact ⟨(c • wordMap T w, c • continuousEnd (L.wordMap w)), ⟨c, w, hc, rfl⟩, rfl⟩
  have hclosed : Prod.snd '' closure (J : Set (MatrixMap d × (V →L[ℝ] V))) =
      closure (Prod.snd '' (J : Set (MatrixMap d × (V →L[ℝ] V)))) := by
    apply Set.Subset.antisymm (image_closure_subset_closure_image continuous_snd)
    exact closure_minimal (Set.image_mono subset_closure) P.isClosed_continuousProjection
  ext g
  change (∃ z ∈ closure (J : Set (MatrixMap d × (V →L[ℝ] V))), z.2.toLinearMap = g) ↔
    continuousEnd g ∈ closure
      (L.rescaledWords.map (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).toMonoidHom :
        Set (V →L[ℝ] V))
  rw [← hj, ← hclosed]
  constructor
  · rintro ⟨z, hz, hzg⟩
    refine ⟨z, hz, ContinuousLinearMap.ext fun x => ?_⟩
    exact LinearMap.congr_fun hzg x
  · rintro ⟨z, hz, hzg⟩
    exact ⟨z, hz, by simpa using congrArg ContinuousLinearMap.toLinearMap hzg⟩

end FiniteMemory
