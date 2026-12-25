/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Core.Word

@[expose] public section

noncomputable section

namespace FiniteMemory

namespace LinearModel

variable {A : Type*} {p : WordLaw A} {V W : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem word_state_mem_reachable (C : LinearModel p W) (w : List A) :
    C.wordMap w C.start ∈ C.reachable := Submodule.subset_span ⟨w, rfl⟩

theorem word_state_snoc (C : LinearModel p W) (w : List A) (a : A) :
    C.wordMap (w ++ [a]) C.start = C.letter a (C.wordMap w C.start) := by
  change FiniteMemory.wordMap C.letter (w ++ [a]) C.start = _
  rw [FiniteMemory.wordMap_append, FiniteMemory.wordMap_singleton]
  rfl

theorem letter_mem_reachable (C : LinearModel p W) (a : A) {x : W} (hx : x ∈ C.reachable) :
    C.letter a x ∈ C.reachable := by
  have hspan : C.reachable ≤ C.reachable.comap (C.letter a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change C.letter a (C.wordMap w C.start) ∈ C.reachable
    rw [← C.word_state_snoc]
    exact C.word_state_mem_reachable _
  exact hspan hx

/-- A quasi-realization surjects onto the minimal quasi-realization from its reachable subspace. -/
theorem exists_reachable_quotient (C : LinearModel p W) (L : LinearModel p V) (hL : L.Minimal) :
    ∃ q : C.reachable →ₗ[ℝ] V, Function.Surjective q ∧
      (∀ w, q ⟨C.wordMap w C.start, C.word_state_mem_reachable w⟩ = L.wordMap w L.start) ∧
      (∀ X : C.reachable, C.readout X = L.readout (q X)) ∧
      (∀ a (X : C.reachable),
        q ⟨C.letter a X, C.letter_mem_reachable a X.property⟩ = L.letter a (q X)) := by
  let states (w : List A) := (C.wordMap w C.start, L.wordMap w L.start)
  let J := Submodule.span ℝ (Set.range states)
  have hJ (w : List A) : states w ∈ J := Submodule.subset_span ⟨w, rfl⟩
  let fst := LinearMap.fst ℝ W V
  let snd := LinearMap.snd ℝ W V
  have hCompatibility (x : J) (v : List A) :
      C.readout (C.wordMap v x.1.1) = L.readout (L.wordMap v x.1.2) := by
    let δ := (C.readout.comp (C.wordMap v)).comp fst - (L.readout.comp (L.wordMap v)).comp snd
    have hker : J ≤ LinearMap.ker δ := Submodule.span_le.mpr (by
      rintro _ ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      change C.readout (C.wordMap v (C.wordMap w C.start)) -
        L.readout (L.wordMap v (L.wordMap w L.start)) = 0
      rw [sub_eq_zero]
      simpa only [FiniteMemory.wordMap_append, mul_apply_eq_comp] using
        (C.eval (w ++ v)).trans (L.eval (w ++ v)).symm)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker x.2))
  have hfst : J.map fst = C.reachable := by
    change (Submodule.span ℝ (Set.range states)).map fst = C.reachable
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let proj : J →ₗ[ℝ] C.reachable := (fst.comp J.subtype).codRestrict _
    (fun x => hfst ▸ Submodule.mem_map.mpr ⟨x, x.2, rfl⟩)
  have hproj : Function.Bijective proj := by
    constructor
    · intro x y heq
      have hxy : x.1.1 = y.1.1 := congrArg Subtype.val heq
      have hy : x.1.2 = y.1.2 := L.eq_of_observable hL.2 (fun v => by
        rw [← hCompatibility x v, ← hCompatibility y v, hxy])
      exact Subtype.ext (Prod.ext hxy hy)
    · intro x
      have hx : (x : W) ∈ J.map fst := hfst.symm ▸ x.2
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let e := LinearEquiv.ofBijective proj hproj
  let q : C.reachable →ₗ[ℝ] V := (snd.comp J.subtype).comp e.symm.toLinearMap
  have hq (w : List A) : q ⟨C.wordMap w C.start, C.word_state_mem_reachable w⟩ =
      L.wordMap w L.start := by
    have he : e ⟨states w, hJ w⟩ = ⟨C.wordMap w C.start, C.word_state_mem_reachable w⟩ := rfl
    rw [← he]
    simp [q, snd, states]
  refine ⟨q, ?_, hq, ?_, ?_⟩
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hL.1]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hq w⟩
  · intro x
    have he (x : C.reachable) : (e.symm x).1.1 = x.1 :=
      congrArg Subtype.val (e.apply_symm_apply x)
    simpa only [q, snd, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.snd_apply,
      LinearEquiv.coe_coe, FiniteMemory.wordMap_nil, one_apply_eq_self, he] using
        hCompatibility (e.symm x) []
  · intro a x
    let letterR : C.reachable →ₗ[ℝ] C.reachable := (C.letter a).restrict
      (fun z hz => C.letter_mem_reachable a hz)
    have hEq : q.comp letterR = (L.letter a).comp q := by
      have hspan : Submodule.span ℝ (Set.range fun w =>
          (⟨C.wordMap w C.start, C.word_state_mem_reachable w⟩ : C.reachable)) = ⊤ := by
        apply Submodule.map_injective_of_injective (f := C.reachable.subtype) Subtype.val_injective
        rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
        rfl
      let δ := q.comp letterR - (L.letter a).comp q
      have hker : (⊤ : Submodule ℝ C.reachable) ≤ LinearMap.ker δ := by
        rw [← hspan]
        apply Submodule.span_le.mpr
        rintro _ ⟨w, rfl⟩
        apply LinearMap.mem_ker.mpr
        change q (letterR _) - L.letter a (q ⟨_, C.word_state_mem_reachable w⟩) = 0
        rw [sub_eq_zero, hq w]
        have he : letterR ⟨C.wordMap w C.start, C.word_state_mem_reachable w⟩ =
            ⟨C.wordMap (w ++ [a]) C.start, C.word_state_mem_reachable (w ++ [a])⟩ := by
          apply Subtype.ext
          exact (C.word_state_snoc w a).symm
        rw [he, hq, L.word_state_snoc]
      apply LinearMap.ext
      intro z
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker Submodule.mem_top))
    exact LinearMap.congr_fun hEq x

end LinearModel

end FiniteMemory
