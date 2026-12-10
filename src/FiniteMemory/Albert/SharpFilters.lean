module

public import FiniteMemory.Albert.BinaryFilter
public import FiniteMemory.Albert.AtomTests

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert
open AlbertSequential AlbertSequential.NativeAnalysis

/-- An atom and its complementary idempotent are explicit nonzero kernel
vectors for the two opposite ideal outcomes. -/
theorem ideal_filters_not_injective (p : Albert) (hp : IsAtom p) :
    ¬ Function.Injective (quadraticMapLinear p) ∧
    ¬ Function.Injective (quadraticMapLinear (albertUnit - p)) := by
  have kills (a x : Albert) (ha : jordanMul a a = a) (hax : jordanMul a x = 0) :
      quadraticMapLinear a x = 0 := by
    rw [quadraticMapLinear_apply, quadraticMap, ha, hax, jordanMul_zero_right, smul_zero, sub_zero]
  have hk := kills p (albertUnit - p) hp.1 (by
    rw [jordanMul_sub_right, jordanMul_albertUnit_right, hp.1, sub_self])
  have hk' := kills (albertUnit - p) p (complementary_idempotent p hp.1) (by
    rw [jordanMul_sub_left, jordanMul_albertUnit_left, hp.1, sub_self])
  have ht : albertTrace albertUnit = 3 := by simp [albertTrace,albertUnit]
  constructor
  · intro h
    have he := congrArg albertTrace (h (hk.trans (map_zero _).symm))
    rw [albertTrace_sub,ht,hp.2,albertTrace_zero] at he
    norm_num at he
  · intro h
    have he := congrArg albertTrace (h (hk'.trans (map_zero _).symm))
    rw [hp.2,albertTrace_zero] at he
    norm_num at he

end FiniteMemory.Albert
