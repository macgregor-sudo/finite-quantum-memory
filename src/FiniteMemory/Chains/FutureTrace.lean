module

public import FiniteMemory.Chains.FutureQuotient

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

open AlbertSequential

variable {A : Type*} {d : ℕ}

theorem rectangular_trace_pairing_separates {d : ℕ} {X Y : Square d}
    (h : ∀ Z, Matrix.trace (X*Z) = Matrix.trace (Y*Z)) : X = Y := by
  ext i j
  have hh := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_comm X _, Matrix.trace_mul_comm Y _,
    Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, one_smul] at hh
  exact hh

noncomputable def explicitFutureEffect (R : TwoSidedChoiData A d) (s : ℤ) (v : List A) :
    Square d :=
  Matrix.of fun i j => Matrix.trace (streamBranch (windowStream R s) 0 v (Matrix.single j i 1))

theorem futureEffect_eq_explicit [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (v : List A) :
    futureEffect R hR s v = explicitFutureEffect R s v := by
  ext i j
  have h := (biWordCP R hR s v).trace_duality 1 (Matrix.single j i 1)
  change Matrix.trace (futureEffect R hR s v * Matrix.single j i 1) =
    Matrix.trace (1 * biWordCP R hR s v (Matrix.single j i 1)) at h
  rw [Matrix.trace_mul_comm (futureEffect R hR s v), Matrix.trace_single_mul,
    one_smul, Matrix.one_mul] at h
  exact h

theorem continuous_explicitFutureEffect (s : ℤ) (v : List A) :
    Continuous (fun R : TwoSidedChoiData A d => explicitFutureEffect R s v) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have h := (continuous_streamBranch (d := d) 0 v).comp
    ((continuous_windowStream s).prodMk (continuous_const (y := (Matrix.single j i 1 : Square d))))
  change Continuous (fun R : TwoSidedChoiData A d =>
    ∑ k : Fin d, streamBranch (windowStream R s) 0 v (Matrix.single j i 1) k k)
  exact continuous_finsetSum _ (fun k _ => (continuous_apply k).comp ((continuous_apply k).comp h))

theorem futureEffect_nil [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) : futureEffect R hR s [] = 1 := by
  apply rectangular_trace_pairing_separates
  intro X
  unfold futureEffect
  rw [RectCPMap.trace_duality]
  rfl

/-- The future effect of `u ++ v` is the adjoint of the map of the word `u` applied to the future
effect of `v` at the later position. -/
theorem futureEffect_append [Fintype A] (R : TwoSidedChoiData A d)
    (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (u v : List A) :
    futureEffect R hR s (u++v) =
      (biWordCP R hR s u).algebraicAdjoint (futureEffect R hR (s+(u.length:ℤ)) v) := by
  apply rectangular_trace_pairing_separates
  intro X
  unfold futureEffect
  rw [RectCPMap.trace_duality, RectCPMap.trace_duality, RectCPMap.trace_duality, biWordCP_append]

noncomputable def compressedFuture [Fintype A] {r : ℕ} {p : WordLaw A}
    (R : TwoSidedChoiData A d) (hR : R ∈ twoSidedSet p d) (K : Rect d r) (v : List A) : Square r :=
  Kᴴ * futureEffect R hR.1 0 v * K


end FiniteMemory.Chains
