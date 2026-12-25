module

public import FiniteMemory.Twelve.WordDensity.GroupClosure
public import FiniteMemoryTargets.RecordBridge

/-!
Lemma 6.8: the normalized prefix states `W_u(e/3)/rec(u)` of the nine-letter process are
states and are dense in the state space of the Albert algebra (`wordDensity`).

The normalized prefix states are the images, scaled to trace one, of the identity element `e` under
words in the letters rescaled to determinant one; that orbit is dense in the trace-one part of the
cone (`FiniteMemory.Twelve.Psi.mem_closure_of_cone`, module `WordDensity.GroupClosure`).
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Psi

open Topology Filter Set AlbertSequential FiniteMemory.Albert FiniteMemory.Chains FiniteMemory.Tools
  FiniteMemory.Jordan

local instance : IsTopologicalAddGroup Octonion :=
  inferInstanceAs (IsTopologicalAddGroup (Quaternion ℝ × Quaternion ℝ))
local instance : ContinuousSMul ℝ Octonion :=
  inferInstanceAs (ContinuousSMul ℝ (Quaternion ℝ × Quaternion ℝ))
local instance : IsTopologicalAddGroup Albert :=
  inferInstanceAs (IsTopologicalAddGroup ((Fin 3 → ℝ) × (Fin 3 → Octonion)))
local instance : ContinuousSMul ℝ Albert :=
  inferInstanceAs (ContinuousSMul ℝ ((Fin 3 → ℝ) × (Fin 3 → Octonion)))

theorem unit_apply_ne_zero (g : AlbertEndˣ) {v : Glennie.Albert} (hv : v ≠ 0) :
    (g : AlbertEnd) v ≠ 0 := by
  intro h0
  have := congrArg (fun y => ((g⁻¹ : AlbertEndˣ) : AlbertEnd) y) h0
  simp only [map_zero] at this
  rw [← mul_apply_eq_comp, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_apply_eq_self] at this
  exact hv this

/-- Letter words in the Albert coordinates of the dependency are positive multiples of words in the
letters rescaled to determinant one, on the Albert algebra with its trace inner product. -/
theorem coordinateEquiv_wordMap (u : List NineLetter) (x : Albert) :
    Native.coordinateEquiv (FiniteMemory.wordMap nineLetterMap u x) =
      nineLetterExponentScalar ^ u.length •
        (exponentWord u.reverse : AlbertEnd) (Native.coordinateEquiv x) := by
  induction u generalizing x with
  | nil => simp [exponentWord]
  | cons a u ih =>
    rw [FiniteMemory.wordMap_cons, mul_apply_eq_comp, ih, nineLetterMap_exponential, map_smul,
      smul_smul, ← pow_succ, List.length_cons, List.reverse_cons]
    congr 1
    simp only [exponentWord, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Units.val_mul, mul_apply_eq_comp,
      nineLetterExponentUnit, coe_expEndUnit]

theorem foldl_step_eq (w : List FiniteMemoryTargets.Letter) (x : FiniteMemoryTargets.Albert) :
    w.foldl FiniteMemoryTargets.step x = FiniteMemory.wordMap nineLetterMap w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change w.foldl FiniteMemoryTargets.step (FiniteMemoryTargets.step x a) =
      FiniteMemory.wordMap nineLetterMap w (nineLetterMap a x)
    rw [FiniteMemoryTargets.step_eq]
    exact ih _

theorem foldl_start_eq (w : List FiniteMemoryTargets.Letter) :
    w.foldl FiniteMemoryTargets.step ((1 / 3 : ℝ) • FiniteMemoryTargets.unit) =
      FiniteMemory.wordMap nineLetterMap w tracialStart :=
  foldl_step_eq w _

theorem record_eq_trace (w : List FiniteMemoryTargets.Letter) :
    FiniteMemoryTargets.record w = albertTrace (FiniteMemory.wordMap nineLetterMap w tracialStart) := by
  unfold FiniteMemoryTargets.record
  rw [foldl_start_eq]
  rfl

theorem coordinateEquiv_tracialStart :
    Native.coordinateEquiv tracialStart = (1 / 3 : ℝ) • Native.data.unit := by
  rw [tracialStart, map_smul, Native.map_unit]

theorem coordinateEquiv_word_ne_zero (w : List NineLetter) :
    Native.coordinateEquiv (FiniteMemory.wordMap nineLetterMap w tracialStart) ≠ 0 := by
  rw [coordinateEquiv_wordMap, coordinateEquiv_tracialStart, map_smul]
  refine smul_ne_zero (pow_ne_zero _ nineLetterExponentScalar_pos.ne') (smul_ne_zero
    (by norm_num) (unit_apply_ne_zero _ Native.isSimple.1))

theorem record_pos (w : List FiniteMemoryTargets.Letter) : 0 < FiniteMemoryTargets.record w := by
  rw [record_eq_trace, ← Native.map_trace]
  apply trace_pos_of_cone _ (coordinateEquiv_word_ne_zero w)
  exact (Native.mem_cone_iff _).mpr (nineLetterWord_positive w _ tracialStart_density.1)

/-- The prefix state is the orbit point of the reversed word, scaled to trace one. -/
theorem coordinateEquiv_prefixState (u : List FiniteMemoryTargets.Letter) :
    Native.coordinateEquiv (prefixState u) = wordState u.reverse := by
  have h : prefixState u = (FiniteMemoryTargets.record u)⁻¹ •
      FiniteMemory.wordMap nineLetterMap u tracialStart := by
    unfold prefixState
    rw [foldl_start_eq]
    rfl
  rw [h, map_smul, record_eq_trace, ← Native.map_trace]
  change nrm (Native.coordinateEquiv (FiniteMemory.wordMap nineLetterMap u tracialStart)) = _
  rw [coordinateEquiv_wordMap, coordinateEquiv_tracialStart, map_smul, smul_smul,
    nrm_smul _ (mul_ne_zero (pow_ne_zero _ nineLetterExponentScalar_pos.ne') (by norm_num))]
  rfl

theorem tr_smul (c : ℝ) (x : Albert) :
    FiniteMemoryTargets.tr (c • x : Albert) = c * albertTrace x := by
  unfold FiniteMemoryTargets.tr albertTrace
  rw [Finset.mul_sum]
  rfl

theorem continuous_coordinateEquiv_symm :
    Continuous (fun v : Glennie.Albert =>
      (Native.coordinateEquiv.symm v : FiniteMemoryTargets.Albert)) := by
  have := LinearMap.continuous_of_finiteDimensional Native.coordinateEquiv.symm.toLinearMap
  exact this

end FiniteMemory.Twelve.Psi

namespace FiniteMemory.Twelve

open Psi AlbertSequential FiniteMemory.Albert FiniteMemory.Jordan

/-- Lemma 6.8. -/
theorem wordDensity : WordDensityStatement := by
  constructor
  · rintro _ ⟨w, rfl⟩
    have hX := nineLetterWord_positive w _ tracialStart_density.1
    have hr := record_pos w
    obtain ⟨y, hy⟩ := NativeAnalysis.isPositive_smul _ _ (inv_nonneg.mpr hr.le) hX
    have hp : prefixState w = ((FiniteMemoryTargets.record w)⁻¹ •
        FiniteMemory.wordMap nineLetterMap w tracialStart : Albert) := by
      unfold prefixState
      rw [foldl_start_eq]
      rfl
    refine ⟨⟨y, hp.trans (hy.trans (FiniteMemoryTargets.jordan_eq y y).symm)⟩, ?_⟩
    calc FiniteMemoryTargets.tr (prefixState w)
        = FiniteMemoryTargets.tr ((FiniteMemoryTargets.record w)⁻¹ •
            FiniteMemory.wordMap nineLetterMap w tracialStart : Albert) := congrArg _ hp
      _ = (FiniteMemoryTargets.record w)⁻¹ *
            albertTrace (FiniteMemory.wordMap nineLetterMap w tracialStart) := tr_smul _ _
      _ = 1 := by rw [← record_eq_trace, inv_mul_cancel₀ hr.ne']
  · rintro ρ ⟨⟨y, hy⟩, htr⟩
    have hpos : IsPositive (ρ : Albert) := ⟨y, by rw [hy, FiniteMemoryTargets.jordan_eq]⟩
    have hcone := (Native.mem_cone_iff _).mpr hpos
    have htr' : Native.data.trace (Native.coordinateEquiv (ρ : Albert)) = 1 :=
      (Native.map_trace (ρ : Albert)).trans htr
    have h1 := mem_closure_of_cone hcone htr'
    have h2 := image_closure_subset_closure_image continuous_coordinateEquiv_symm
      (Set.mem_image_of_mem _ h1)
    have h3 : (fun v => (Native.coordinateEquiv.symm v : FiniteMemoryTargets.Albert))
        (Native.coordinateEquiv (ρ : Albert)) = ρ := Native.coordinateEquiv.symm_apply_apply _
    have h4 : ρ ∈ closure ((fun v => (Native.coordinateEquiv.symm v : FiniteMemoryTargets.Albert)) ''
        Set.range wordState) := Set.mem_of_eq_of_mem h3.symm h2
    refine closure_mono ?_ h4
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w.reverse, ?_⟩
    apply Native.coordinateEquiv.injective
    rw [LinearEquiv.apply_symm_apply, coordinateEquiv_prefixState, List.reverse_reverse]

end FiniteMemory.Twelve
