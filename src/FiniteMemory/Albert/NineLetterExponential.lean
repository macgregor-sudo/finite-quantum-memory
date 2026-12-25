module

public import FiniteMemory.Albert.NormalizedFilter

/-! The exponential generators of the concrete rational example. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Albert

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Jordan FiniteMemory.Tools
open scoped BigOperators

def nineLetterExponentScale : ℝ := 2 * Real.log 2

def nineLetterExponentScalar : ℝ := (1 / 18 : ℝ) * Real.exp (nineLetterExponentScale / 3)

def nineLetterExpCenter (a : NineLetter) : Glennie.Albert :=
  nineLetterExponentScale • (Native.coordinateEquiv (nineLetterAtom a) -
    (1 / 3 : ℝ) • Native.data.unit)

theorem nineLetterExponentScalar_pos : 0 < nineLetterExponentScalar := by
  unfold nineLetterExponentScalar
  positivity

/-- The rational letter on the Albert algebra with its trace inner product is a positive scalar
times the exponential of the centered multiplication operator. -/
theorem nineLetterMap_exponential (a : NineLetter) (x : Albert) :
    Native.coordinateEquiv (nineLetterMap a x) =
      nineLetterExponentScalar •
        expEnd (Native.data.product.product (nineLetterExpCenter a)) (Native.coordinateEquiv x) := by
  rw [nineLetterMap_apply, map_smul]
  have h := quadratic_ratio_exponential (rationalFrames a.1) a.2 1 2 (by norm_num) x
  have h' : Native.coordinateEquiv (quadraticMap (albertUnit + nineLetterAtom a) x) =
      Real.exp (nineLetterExponentScale / 3) •
        expEnd (Native.data.product.product (nineLetterExpCenter a)) (Native.coordinateEquiv x) := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num, one_smul, one_pow, one_mul,
      nineLetterAtom, centeredMultiplication, nineLetterExpCenter, nineLetterExponentScale] using h
  rw [h', smul_smul]
  rfl

theorem nineLetterExpCenter_traceless (a : NineLetter) :
    Native.data.trace (nineLetterExpCenter a) = 0 := by
  have ht : Native.data.trace Native.data.unit = (3 : ℝ) :=
    Native.data.trace_unit_eq_frame_size Native.standardFrame
  have hp : albertTrace (nineLetterAtom a) = 1 := ((rationalFrames a.1).atoms a.2).2
  rw [nineLetterExpCenter, map_smul, map_sub, map_smul, Native.map_trace, ht, hp]
  norm_num

theorem nineLetterExp_mem_coneGroup (a : NineLetter) :
    expEndUnit (Native.data.product.product (nineLetterExpCenter a)) ∈ Native.data.coneGroup :=
  Native.data.exp_multiplication_mem_coneGroup Native.isSimple _ (nineLetterExpCenter_traceless a)

end FiniteMemory.Albert
