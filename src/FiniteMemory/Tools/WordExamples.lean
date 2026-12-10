/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FiniteMemory.Core.Word
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

namespace FiniteMemory.Tools

open Filter
open scoped Topology

/-- Real coordinatewise scaling on the plane. -/
noncomputable def diagonalEnd (s r : ℝ) : Module.End ℝ (ℝ × ℝ) :=
  (s • LinearMap.id).prodMap (r • LinearMap.id)

@[simp] theorem diagonalEnd_apply (s r : ℝ) (x : ℝ × ℝ) :
    diagonalEnd s r x = (s * x.1, r * x.2) := rfl

@[simp] theorem diagonalEnd_mul (s r s' r' : ℝ) :
    diagonalEnd s r * diagonalEnd s' r' = diagonalEnd (s * s') (r * r') := by
  apply LinearMap.ext
  intro x
  simp [mul_apply_eq_comp, mul_assoc]

@[simp] theorem diagonalEnd_one : diagonalEnd 1 1 = 1 := by
  apply LinearMap.ext
  intro x
  simp

theorem diagonalEnd_pow (s r : ℝ) (n : ℕ) : (diagonalEnd s r) ^ n = diagonalEnd (s ^ n) (r ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- The one-letter function `p(a^n) = (1 + r^n)/2`, represented by the diagonal operator
`diag(1, r)`; the second coordinate contracts strictly when `r < 1`. -/
noncomputable def diagonalWordLaw (r : ℝ) (hr : 0 ≤ r) : WordLaw Unit where
  weight w := (1 + r ^ w.length) / 2
  nonneg w := div_nonneg (add_nonneg zero_le_one (pow_nonneg hr _)) (by norm_num)
  empty := by norm_num

noncomputable def diagonalWordModel (r : ℝ) (hr : 0 ≤ r) :
    LinearModel (diagonalWordLaw r hr) (ℝ × ℝ) where
  letter _ := diagonalEnd 1 r
  start := (1 / 2, 1 / 2)
  readout := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  eval w := by
    change _ = (1 + r ^ w.length) / 2
    rw [wordMap_const, diagonalEnd_pow]
    simp only [one_pow, diagonalEnd_apply, one_mul, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply]
    ring

theorem diagonalWordModel_minimal (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≠ 1) :
    (diagonalWordModel r hr).Minimal := by
  let L := diagonalWordModel r hr
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr₁.symm
  have hzero : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ L.reachable := by
    exact Submodule.subset_span ⟨[], rfl⟩
  have hone : ((1 / 2, r / 2) : ℝ × ℝ) ∈ L.reachable := by
    refine Submodule.subset_span ⟨[()], ?_⟩
    simp [L, LinearModel.wordMap, diagonalWordModel, div_eq_mul_inv]
  have hzero' : (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) ∈ L.observable := by
    exact Submodule.subset_span ⟨[], rfl⟩
  have hone' : (LinearMap.fst ℝ ℝ ℝ + r • LinearMap.snd ℝ ℝ ℝ) ∈ L.observable := by
    refine Submodule.subset_span ⟨[()], ?_⟩
    apply LinearMap.ext
    intro x
    simp [L, LinearModel.wordMap, diagonalWordModel]
  constructor
  · apply top_unique
    rintro ⟨x, y⟩ _
    let t := 2 * (x - y) / (1 - r)
    have h := L.reachable.add_mem (L.reachable.smul_mem (2 * x - t) hzero)
      (L.reachable.smul_mem t hone)
    convert h using 1
    apply Prod.ext <;> dsimp [t] <;> field_simp <;> ring
  · apply top_unique
    intro f _
    let t := (f (1, 0) - f (0, 1)) / (1 - r)
    have h := L.observable.add_mem (L.observable.smul_mem (f (1, 0) - t) hzero')
      (L.observable.smul_mem t hone')
    convert h using 1
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hxy : f (x, y) = x * f (1, 0) + y * f (0, 1) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hxy]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      smul_eq_mul]
    dsimp [t]
    field_simp
    ring

/-- Coordinatewise nonzero scaling as an invertible real endomorphism. -/
noncomputable def diagonalEndUnit {s r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    (Module.End ℝ (ℝ × ℝ))ˣ where
  val := diagonalEnd s r
  inv := diagonalEnd s⁻¹ r⁻¹
  val_inv := by simp [hs, hr]
  inv_val := by simp [hs, hr]

private theorem diagonalWordModel_closed_bounds (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (T : Module.End ℝ (ℝ × ℝ)) (hT : T ∈ (diagonalWordModel r hr).closedWordSemigroup) :
    (T (0, 1)).2 ≤ (T (1, 0)).1 := by
  let V := ℝ × ℝ
  let L := diagonalWordModel r hr
  let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) V
  let S := L.rescaledWords.map e.toMonoidHom
  let K : Set (V →L[ℝ] V) := {T | (T (0, 1)).2 ≤ (T (1, 0)).1}
  have hK : IsClosed K := isClosed_le
    ((ContinuousLinearMap.apply ℝ V (0, 1)).continuous.snd)
    ((ContinuousLinearMap.apply ℝ V (1, 0)).continuous.fst)
  have hSK : (S : Set (V →L[ℝ] V)) ⊆ K := by
    rintro _ ⟨F, ⟨c, w, hc, rfl⟩, rfl⟩
    change ((c • L.wordMap w) (0, 1)).2 ≤ ((c • L.wordMap w) (1, 0)).1
    simp only [LinearModel.wordMap, L, diagonalWordModel, wordMap_const, diagonalEnd_pow, one_pow,
      LinearMap.smul_apply, diagonalEnd_apply, mul_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁ : r ^ w.length ≤ 1) hc.le
  change e T ∈ closure (S : Set (V →L[ℝ] V)) at hT
  exact closure_minimal hSK hK hT

/-- For `0 < r < 1` the letter `diag(1, r)` of the minimal diagonal quasi-realization and all its
positive multiples lie in the closed word monoid and are invertible as linear maps, but none is
a unit, since their inverses do not lie in the monoid. -/
theorem diagonalWordModel_not_wordUnit (r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (c : ℝ) (hc : 0 < c) :
    ¬ ∃ g ∈ (diagonalWordModel r hr.le).wordUnits,
      (g : Module.End ℝ (ℝ × ℝ)) = c • (diagonalWordModel r hr.le).letter () := by
  rintro ⟨g, hg, hv⟩
  have hs : c • diagonalEnd 1 r = diagonalEnd c (c * r) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> simp [mul_assoc]
  have hg' : g = diagonalEndUnit hc.ne' (mul_pos hc hr).ne' := Units.ext (hv.trans hs)
  rw [hg'] at hg
  have hb := diagonalWordModel_closed_bounds r hr.le hr₁.le _
    ((diagonalWordModel r hr.le).closedWordSemigroup.inv_val_mem_of_mem_units hg)
  change (diagonalEnd c⁻¹ (c * r)⁻¹ (0, 1)).2 ≤ (diagonalEnd c⁻¹ (c * r)⁻¹ (1, 0)).1 at hb
  simp only [diagonalEnd_apply, mul_one] at hb
  have hlt : c⁻¹ < (c * r)⁻¹ := (inv_lt_inv₀ hc (mul_pos hc hr)).mpr (by nlinarith)
  exact (not_lt_of_ge hb) hlt

/-- A contracting coordinate can disappear in the closed word monoid. -/
theorem diagonalEnd_singularLimit (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    diagonalEnd 1 0 ∈ (diagonalWordModel r hr).closedWordSemigroup ∧
      ¬ IsUnit (diagonalEnd 1 0) := by
  constructor
  · let L := diagonalWordModel r hr
    let e := Module.End.toContinuousLinearMap (𝕜 := ℝ) (ℝ × ℝ)
    let S := L.rescaledWords.map e.toMonoidHom
    change e (diagonalEnd 1 0) ∈ closure (S : Set _)
    have hdiag (x : ℝ) : e (diagonalEnd 1 x) = e (diagonalEnd 1 0) + x • e (diagonalEnd 0 1) := by
      rw [← map_smul, ← map_add]
      apply congrArg e
      apply LinearMap.ext
      intro v
      apply Prod.ext <;> simp
    have hcont : Continuous (fun x : ℝ => e (diagonalEnd 1 x)) := by
      rw [funext hdiag]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hpow := (hcont.continuousAt (x := 0)).tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr₁)
    apply mem_closure_of_tendsto hpow
    apply Filter.Eventually.of_forall
    intro n
    have hword : L.wordMap (List.replicate n ()) = diagonalEnd 1 (r ^ n) := by
      simp [L, LinearModel.wordMap, diagonalWordModel, wordMap_const, diagonalEnd_pow]
    refine ⟨diagonalEnd 1 (r ^ n), ⟨1, List.replicate n (), zero_lt_one, ?_⟩, rfl⟩
    rw [one_smul, hword]
  · rintro ⟨g, hg⟩
    have hinj : Function.Injective (diagonalEnd 1 0) := by
      rw [← hg]
      intro v w hvw
      have hv (z : ℝ × ℝ) : (↑g⁻¹ : Module.End ℝ (ℝ × ℝ)) ((g : Module.End ℝ (ℝ × ℝ)) z) = z :=
        congrArg (fun T : Module.End ℝ (ℝ × ℝ) => T z) (Units.inv_mul g)
      rw [← hv v, ← hv w, hvw]
    have hEq := hinj (show diagonalEnd 1 0 (0, 1) = diagonalEnd 1 0 (0, 0) by simp)
    exact one_ne_zero (congrArg Prod.snd hEq)

/-- The one-letter function on words assigning weight one to every word. -/
noncomputable def constantWordLaw : WordLaw Unit where
  weight _ := 1
  nonneg _ := zero_le_one
  empty := rfl

noncomputable def constantWordModel : LinearModel constantWordLaw ℝ where
  letter _ := 1
  start := 1
  readout := LinearMap.id
  eval w := by
    change _ = (1 : ℝ)
    simp [wordMap_const]

noncomputable def constantWordModelDiagonal (r : ℝ) : LinearModel constantWordLaw (ℝ × ℝ) where
  letter _ := diagonalEnd 1 r
  start := (1, 0)
  readout := LinearMap.fst ℝ ℝ ℝ
  eval w := by
    change _ = (1 : ℝ)
    rw [wordMap_const, diagonalEnd_pow]
    simp

theorem constantWordModel_minimal : constantWordModel.Minimal := by
  constructor
  · apply top_unique
    intro x _
    have h : (1 : ℝ) ∈ constantWordModel.reachable := Submodule.subset_span ⟨[], rfl⟩
    simpa using constantWordModel.reachable.smul_mem x h
  · apply top_unique
    intro f _
    have h : LinearMap.id ∈ constantWordModel.observable := Submodule.subset_span ⟨[], rfl⟩
    have hf : f = f 1 • LinearMap.id := by
      apply LinearMap.ext
      intro x
      have hx : f x = x * f 1 := by
        simpa using f.map_smul x (1 : ℝ)
      simp [hx, mul_comm]
    rw [hf]
    exact constantWordModel.observable.smul_mem (f 1) h

theorem constantWordModelDiagonal_not_minimal {r : ℝ} (hr : r ≠ 1) :
    ¬ (constantWordModelDiagonal r).Minimal := by
  intro hm
  have h := ((constantWordModelDiagonal r).scalar_word_iff hm [()]).mpr (by
    intro _ _
    change (1 : ℝ) = 1 * 1
    rw [one_mul])
  have hx := congrArg (fun T : Module.End ℝ (ℝ × ℝ) => (T (0, 1)).2) h
  rw [show constantWordLaw [()] = 1 from rfl, one_smul] at hx
  change (FiniteMemory.wordMap (fun _ : Unit => diagonalEnd 1 r) [()] (0, 1)).2 = 1 at hx
  exact hr (by simpa using hx)

/-- The constant function has a minimal quasi-realization whose identity letter is a unit,
and a larger quasi-realization whose letter `diag(1, r)` is invertible as a linear map but is not a
unit, since its inverse does not lie in the closed word monoid. -/
theorem constantWordModel_units_differ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    (1 : (Module.End ℝ ℝ)ˣ) ∈ constantWordModel.wordUnits ∧
      ¬ ∃ g ∈ (constantWordModelDiagonal r).wordUnits,
        (g : Module.End ℝ (ℝ × ℝ)) = (constantWordModelDiagonal r).letter () := by
  refine ⟨constantWordModel.wordUnits.one_mem, ?_⟩
  simpa only [one_smul] using! diagonalWordModel_not_wordUnit r hr hr₁ 1 zero_lt_one

example : wordMap (fun b : Bool => (if b then not else fun _ => false : Function.End Bool))
    [false, true] false = true := rfl

example : wordMap (fun b : Bool => (if b then not else fun _ => false : Function.End Bool))
    [true, false] false = false := rfl

end FiniteMemory.Tools
