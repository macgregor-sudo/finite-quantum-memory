/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

namespace FiniteMemory

variable {A : Type*} {M : Type*} [Monoid M]

/-- The first letter of a word acts first. -/
def wordMap (letters : A → M) : List A → M
  | [] => 1
  | a :: w => wordMap letters w * letters a

@[simp] theorem wordMap_nil (letters : A → M) : wordMap letters [] = 1 := rfl

@[simp] theorem wordMap_cons (letters : A → M) (a : A) (w : List A) :
    wordMap letters (a :: w) = wordMap letters w * letters a := rfl

@[simp] theorem wordMap_singleton (letters : A → M) (a : A) :
    wordMap letters [a] = letters a := by simp

theorem wordMap_append (letters : A → M) (v w : List A) :
    wordMap letters (v ++ w) = wordMap letters w * wordMap letters v := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih, mul_assoc]

theorem wordMap_const (T : M) (w : List A) : wordMap (fun _ : A => T) w = T ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih => rw [wordMap_cons, ih, List.length_cons, pow_succ]

theorem map_wordMap {N : Type*} [Monoid N] (f : M →* N) (T : A → M) (w : List A) :
    f (wordMap T w) = wordMap (f ∘ T) w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

/-- Finite words have nonnegative weights and the empty word has weight one.
The finiteness of the alphabet is assumed where a finite letter sum is taken. -/
structure WordLaw (A : Type*) where
  weight : List A → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  empty : weight [] = 1

instance : FunLike (WordLaw A) (List A) ℝ where
  coe := WordLaw.weight
  coe_injective := by
    rintro ⟨p, hp, ep⟩ ⟨q, hq, eq⟩ h
    cases h
    rfl

namespace WordLaw

@[simp] theorem apply_nil (p : WordLaw A) : p [] = 1 := p.empty

/-- Normalization: right consistency of the weight of every prefix. -/
def Normalized [Fintype A] (p : WordLaw A) : Prop :=
  ∀ w, ∑ a, p (w ++ [a]) = p w

/-- Stationarity: left consistency of the weight of every suffix. -/
def Stationary [Fintype A] (p : WordLaw A) : Prop :=
  ∀ w, ∑ a, p (a :: w) = p w

end WordLaw

/-- A real quasi-realization evaluates the function by applying the word operator, first letter
first, to the start vector and then applying the readout. -/
structure LinearModel (p : WordLaw A) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  letter : A → Module.End ℝ V
  start : V
  readout : Module.Dual ℝ V
  eval : ∀ w, readout (wordMap letter w start) = p w

namespace LinearModel

variable {p : WordLaw A} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Word operators of the quasi-realization, first letter first. -/
abbrev wordMap (L : LinearModel p V) (w : List A) : Module.End ℝ V :=
  FiniteMemory.wordMap L.letter w

theorem wordMap_append (L : LinearModel p V) (v w : List A) :
    L.wordMap (v ++ w) = L.wordMap w * L.wordMap v :=
  FiniteMemory.wordMap_append L.letter v w

theorem wordMap_apply_append (L : LinearModel p V) (v w : List A) (x : V) :
    L.wordMap (v ++ w) x = L.wordMap w (L.wordMap v x) := by
  rw [L.wordMap_append, mul_apply_eq_comp]

@[simp] theorem readout_start (L : LinearModel p V) : L.readout L.start = 1 := by
  simpa using L.eval []

/-- The span of all states reached by words from the start. -/
def reachable (L : LinearModel p V) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range fun w => L.wordMap w L.start)

/-- The span of all readouts preceded by a word. -/
def observable (L : LinearModel p V) : Submodule ℝ (Module.Dual ℝ V) :=
  Submodule.span ℝ (Set.range fun w => L.readout.comp (L.wordMap w))

/-- A minimal quasi-realization has full reachable span and full observable span. -/
def Minimal (L : LinearModel p V) : Prop := L.reachable = ⊤ ∧ L.observable = ⊤

theorem eq_of_reachable (L : LinearModel p V) (hr : L.reachable = ⊤)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {f g : V →ₗ[ℝ] W}
    (h : ∀ w, f (L.wordMap w L.start) = g (L.wordMap w L.start)) : f = g := by
  have hker : L.reachable ≤ LinearMap.ker (f - g) := Submodule.span_le.mpr (by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa [sub_eq_zero] using h w))
  apply LinearMap.ext
  intro x
  have hx : x ∈ L.reachable := by rw [hr]; exact Submodule.mem_top
  have hzero := LinearMap.mem_ker.mp (hker hx)
  exact sub_eq_zero.mp hzero

theorem eq_of_observable (L : LinearModel p V) (ho : L.observable = ⊤) {x y : V}
    (h : ∀ w, L.readout (L.wordMap w x) = L.readout (L.wordMap w y)) : x = y := by
  have hker : L.observable ≤ LinearMap.ker (Module.Dual.eval ℝ V (x - y)) :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      change (L.readout.comp (L.wordMap w)) (x - y) = 0
      rw [map_sub, sub_eq_zero]
      exact h w)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ (x - y)).mp
  intro φ
  have hφ : φ ∈ L.observable := by rw [ho]; exact Submodule.mem_top
  exact LinearMap.mem_ker.mp (hker hφ)

/-- The linear normalization equation. -/
def Normalized [Fintype A] (L : LinearModel p V) : Prop :=
  (∑ a, L.readout.comp (L.letter a)) = L.readout

/-- The linear stationarity equation. -/
def Stationary [Fintype A] (L : LinearModel p V) : Prop :=
  (∑ a, L.letter a L.start) = L.start

theorem normalized_iff [Fintype A] (L : LinearModel p V) (hr : L.reachable = ⊤) :
    p.Normalized ↔ L.Normalized := by
  have heval (w : List A) :
      (∑ a, L.readout.comp (L.letter a)) (L.wordMap w L.start) =
        ∑ a, p (w ++ [a]) := by
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    simpa [L.wordMap_apply_append, LinearModel.wordMap] using L.eval (w ++ [a])
  constructor
  · intro hp
    apply L.eq_of_reachable hr
    intro w
    rw [heval, hp w, L.eval w]
  · intro hL w
    rw [← heval, hL, L.eval w]

theorem stationary_iff [Fintype A] (L : LinearModel p V) (ho : L.observable = ⊤) :
    p.Stationary ↔ L.Stationary := by
  have heval (w : List A) :
      L.readout (L.wordMap w (∑ a, L.letter a L.start)) = ∑ a, p (a :: w) := by
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    simpa [LinearModel.wordMap, mul_apply_eq_comp] using L.eval (a :: w)
  constructor
  · intro hp
    apply L.eq_of_observable ho
    intro w
    rw [heval, hp w, L.eval w]
  · intro hL w
    rw [← heval, hL, L.eval w]

theorem insertion_of_scalar_word (L : LinearModel p V) {w : List A} {c : ℝ}
    (h : L.wordMap w = c • 1) (v v' : List A) :
    p (v ++ w ++ v') = c * p (v ++ v') := by
  rw [← L.eval (v ++ w ++ v'), ← L.eval (v ++ v')]
  simp only [L.wordMap_apply_append, h, LinearMap.smul_apply, one_apply_eq_self,
    map_smul, smul_eq_mul]

theorem scalar_word_weight (L : LinearModel p V) {w : List A} {c : ℝ}
    (h : L.wordMap w = c • 1) : p w = c := by
  simpa using L.insertion_of_scalar_word h [] []

/-- In a minimal quasi-realization, insertion of a word multiplies the value of every word by the
value of the inserted word exactly when the word operator is the corresponding scalar map. -/
theorem scalar_word_iff (L : LinearModel p V) (hm : L.Minimal) (w : List A) :
    L.wordMap w = p w • 1 ↔ ∀ v v' : List A, p (v ++ w ++ v') = p w * p (v ++ v') := by
  constructor
  · exact L.insertion_of_scalar_word
  · intro h
    apply L.eq_of_reachable hm.1
    intro v
    apply L.eq_of_observable hm.2
    intro v'
    have hv := h v v'
    rw [← L.eval (v ++ w ++ v'), ← L.eval (v ++ v')] at hv
    simp only [L.wordMap_apply_append] at hv
    simpa only [LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul] using hv

/-- A scalar word in any quasi-realization acts by the same scalar in every minimal
quasi-realization. -/
theorem scalar_word_of_model (L : LinearModel p V) (hm : L.Minimal)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L' : LinearModel p W)
    {w : List A} {c : ℝ} (h : L'.wordMap w = c • 1) : L.wordMap w = c • 1 := by
  have hc := L'.scalar_word_weight h
  rw [← hc]
  apply (L.scalar_word_iff hm w).mpr
  simpa only [hc] using L'.insertion_of_scalar_word h

/-- The positive rescalings of all word operators form a submonoid. -/
def rescaledWords (L : LinearModel p V) : Submonoid (Module.End ℝ V) where
  carrier := {T | ∃ (c : ℝ) (w : List A), 0 < c ∧ T = c • L.wordMap w}
  one_mem' := ⟨1, [], zero_lt_one, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, w₁, h₁, rfl⟩ ⟨c₂, w₂, h₂, rfl⟩
    refine ⟨c₁ * c₂, w₂ ++ w₁, mul_pos h₁ h₂, ?_⟩
    change (c₁ • FiniteMemory.wordMap L.letter w₁) *
        (c₂ • FiniteMemory.wordMap L.letter w₂) =
      (c₁ * c₂) • FiniteMemory.wordMap L.letter (w₂ ++ w₁)
    rw [FiniteMemory.wordMap_append, smul_mul_assoc, mul_smul_comm, smul_smul]

end LinearModel

namespace LinearModel

variable {p : WordLaw A} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The forward word submonoid closed in the Euclidean endomorphism topology.
The finite-dimensional identification with continuous linear maps supplies the topology. -/
noncomputable def closedWordSemigroup (L : LinearModel p V) : Submonoid (Module.End ℝ V) :=
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  (L.rescaledWords.map e.toMonoidHom).topologicalClosure.comap e.toMonoidHom

/-- The group of units of the closed word monoid (the closure of the positively rescaled word
operators): invertible maps that lie in that monoid together with their inverses. -/
noncomputable def wordUnits (L : LinearModel p V) : Subgroup (Module.End ℝ V)ˣ :=
  L.closedWordSemigroup.units

theorem rescaledWords_le_closedWordSemigroup (L : LinearModel p V) :
    L.rescaledWords ≤ L.closedWordSemigroup := by
  intro T hT
  exact Submonoid.le_topologicalClosure _ ⟨T, hT, rfl⟩

theorem smul_wordMap_mem_closedWordSemigroup (L : LinearModel p V) (w : List A)
    {c : ℝ} (hc : 0 < c) : c • L.wordMap w ∈ L.closedWordSemigroup :=
  L.rescaledWords_le_closedWordSemigroup ⟨c, w, hc, rfl⟩

theorem smul_mem_closedWordSemigroup (L : LinearModel p V) {T : Module.End ℝ V}
    (hT : T ∈ L.closedWordSemigroup) {c : ℝ} (hc : 0 < c) :
    c • T ∈ L.closedWordSemigroup := by
  have h := L.closedWordSemigroup.mul_mem (L.smul_wordMap_mem_closedWordSemigroup [] hc) hT
  simpa [LinearModel.wordMap, smul_mul_assoc] using h

/-- A closed set preserved by all letters and positive rescalings is preserved by
the closed word monoid. -/
theorem mapsTo_of_mem_closedWordSemigroup (L : LinearModel p V) {K : Set V} (hK : IsClosed K)
    (hsmul : ∀ c : ℝ, 0 < c → Set.MapsTo (fun x : V => c • x) K K)
    (hletter : ∀ a : A, Set.MapsTo (L.letter a) K K)
    {T : Module.End ℝ V} (hT : T ∈ L.closedWordSemigroup) : Set.MapsTo T K K := by
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  let S := L.rescaledWords.map e.toMonoidHom
  have hword (w : List A) : Set.MapsTo (L.wordMap w) K K := by
    induction w with
    | nil => exact Set.mapsTo_id _
    | cons a w ih => exact ih.comp (hletter a)
  intro x hx
  let F : Set (V →L[ℝ] V) := {f | f x ∈ K}
  have hF : IsClosed F := hK.preimage (ContinuousLinearMap.apply ℝ V x).continuous
  have hSF : (S : Set (V →L[ℝ] V)) ⊆ F := by
    rintro _ ⟨_, ⟨c, w, hc, rfl⟩, rfl⟩
    exact hsmul c hc (hword w hx)
  change e T ∈ closure (S : Set (V →L[ℝ] V)) at hT
  exact closure_minimal hSF hF hT

private theorem swap_mul_eq_smul_one {F G : Module.End ℝ V} {c : ℝ} (hc : c ≠ 0)
    (h : F * G = c • 1) : G * F = c • 1 := by
  have heval (x : V) : F (G x) = c • x :=
    congrArg (fun T : Module.End ℝ V => T x) h
  have hG : Function.Injective G := by
    intro x y hxy
    apply smul_right_injective V hc
    change c • x = c • y
    rw [← heval x, ← heval y, hxy]
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective hG x
  change G (F (G y)) = c • G y
  rw [heval, map_smul]

/-- The inverse of a participating letter in a positive scalar word is the inverse
scalar times the word beginning just after the letter and wrapping to its prefix. -/
theorem cyclic_word_unit (L : LinearModel p V) (v : List A) (a : A) (v' : List A)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (h : L.wordMap (v ++ a :: v') = c • 1) :
    ∃ g ∈ L.wordUnits, (g : Module.End ℝ V) = r • L.letter a ∧
      (↑g⁻¹ : Module.End ℝ V) = (r * c)⁻¹ • L.wordMap (v' ++ v) := by
  have hword : L.wordMap v' * (L.letter a * L.wordMap v) = c • 1 := by
    rw [L.wordMap_append] at h
    simpa [LinearModel.wordMap, mul_assoc] using h
  have hright : L.letter a * L.wordMap (v' ++ v) = c • 1 := by
    rw [L.wordMap_append, ← mul_assoc]
    exact swap_mul_eq_smul_one hc.ne' hword
  have hleft : L.wordMap (v' ++ v) * L.letter a = c • 1 :=
    swap_mul_eq_smul_one hc.ne' hright
  have hscale : r * (r * c)⁻¹ * c = 1 := by
    rw [mul_comm r (r * c)⁻¹, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hr.ne' hc.ne')]
  let g : (Module.End ℝ V)ˣ :=
    { val := r • L.letter a
      inv := (r * c)⁻¹ • L.wordMap (v' ++ v)
      val_inv := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hright, smul_smul, hscale, one_smul]
      inv_val := by
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, hleft, smul_smul,
          mul_comm (r * c)⁻¹ r, hscale, one_smul] }
  refine ⟨g, ?_, rfl, rfl⟩
  apply (L.closedWordSemigroup.mem_units_iff g).mpr
  constructor
  · change r • L.letter a ∈ L.closedWordSemigroup
    simpa [LinearModel.wordMap] using L.smul_wordMap_mem_closedWordSemigroup [a] hr
  · exact L.smul_wordMap_mem_closedWordSemigroup (v' ++ v) (inv_pos.mpr (mul_pos hr hc))

/-- All positive multiples of letters occurring in a positive scalar word are units of the closed word
monoid. -/
theorem letter_mem_wordUnits_of_scalar_word (L : LinearModel p V) {w : List A} {a : A}
    (ha : a ∈ w) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (h : L.wordMap w = c • 1) :
    ∃ g ∈ L.wordUnits, (g : Module.End ℝ V) = r • L.letter a := by
  obtain ⟨v, v', rfl⟩ := List.append_of_mem ha
  obtain ⟨g, hg, hval, _⟩ := L.cyclic_word_unit v a v' hc hr h
  exact ⟨g, hg, hval⟩

/-- A positive scalar word in any quasi-realization certifies the same units in a
minimal quasi-realization. -/
theorem letter_mem_wordUnits_of_scalar_word_in_model (L : LinearModel p V) (hm : L.Minimal)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L' : LinearModel p W)
    {w : List A} {a : A} (ha : a ∈ w) {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : L'.wordMap w = c • 1) :
    ∃ g ∈ L.wordUnits, (g : Module.End ℝ V) = r • L.letter a :=
  L.letter_mem_wordUnits_of_scalar_word ha hc hr (L.scalar_word_of_model hm L' h)

end LinearModel

end FiniteMemory
