module

public import FiniteMemory.Chains.ComparatorCompactness
public import FiniteMemory.Chains.WordMarginals

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

variable {A : Type*}

theorem joinWords_empty {n : ℕ} (u : Word A n) (v : Word A 0) : joinWords u v = u := by
  funext i
  exact Fin.append_left _ _ i

theorem joinWords_eq_snoc {n m : ℕ} (u : Word A n) (v : Word A (m+1)) :
    joinWords u v = Fin.snoc (joinWords u (Fin.init v)) (v (Fin.last m)) := by
  unfold joinWords
  rw [← Fin.append_snoc, Fin.snoc_init_self]

namespace PositiveEndChain

variable {L d : ℕ} {hd : 0 < d}

def windowIndex {r k : ℕ} (h : r+k ≤ L) (t : Fin k) : Fin L :=
  ⟨r+t.val, lt_of_lt_of_le (Nat.add_lt_add_left t.isLt _) h⟩

/-- Start a suffix of length `k` at the state reached by its prefix, with any nonnegative rescaling. -/
noncomputable def afterPrefix (C : PositiveEndChain A (Bonds.uniform L d hd))
    {r k : ℕ} (h : r+k ≤ L) (u : Word A r) (c : ℝ) (hc : 0 ≤ c) :
    PositiveEndChain A (Bonds.uniform k d hd) where
  start := (c : ℂ) • C.forward r ((Nat.le_add_right _ _).trans h) u
  start_positive := (C.forward_positive r _ u).smul (Complex.nonneg_iff.mpr ⟨hc, by simp⟩)
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t := C.site (windowIndex h t)

theorem afterPrefix_forward (C : PositiveEndChain A (Bonds.uniform L d hd))
    {r k : ℕ} (h : r+k ≤ L) (u : Word A r) (c : ℝ) (hc : 0 ≤ c)
    (m : ℕ) (hm : m ≤ k) (v : Word A m) :
    (C.afterPrefix h u c hc).forward m hm v =
      (c : ℂ) • C.forward (r+m) ((Nat.add_le_add_left hm r).trans h) (joinWords u v) := by
  induction m with
  | zero =>
    rw [joinWords_empty]
    rfl
  | succ m ih =>
    let t := windowIndex h (⟨m, Nat.lt_of_succ_le hm⟩ : Fin k)
    let T : Square d →ₗ[ℂ] Square d := (C.site t (v (Fin.last m))).map
    have hv := joinWords_eq_snoc u v
    rw [hv]
    have hf := C.forward_snoc ((Nat.add_le_add_left hm r).trans h)
      (joinWords u (Fin.init v)) (v (Fin.last m))
    change T ((C.afterPrefix h u c hc).forward m (Nat.le_of_succ_le hm) (Fin.init v)) = _
    rw [ih]
    let Y : Square d := C.forward (r+m) ((Nat.add_le_add_left (Nat.le_of_succ_le hm) r).trans h) (joinWords u (Fin.init v))
    let Y' : Square d := C.forward (r+(m+1)) ((Nat.add_le_add_left hm r).trans h) (Fin.snoc (joinWords u (Fin.init v)) (v (Fin.last m)))
    change T ((c : ℂ) • Y) = (c : ℂ) • Y'
    rw [map_smul]
    exact congrArg ((c : ℂ) • ·) hf.symm

variable [Fintype A]

theorem afterPrefix_normalized (C : PositiveEndChain A (Bonds.uniform L d hd))
    (hC : C.IsNormalized) {r k : ℕ} (h : r+k ≤ L) (u : Word A r)
    (hp : 0 < C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u) :
    (C.afterPrefix h u (C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u)⁻¹
      (inv_nonneg.mpr hp.le)).IsNormalized := by
  refine ⟨?_, rfl, fun t X => hC.2.2 (windowIndex h t) X⟩
  let X : Square d := C.forward r ((Nat.le_add_right _ _).trans h) u
  let p := C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u
  have hX : X.PosSemidef := C.forward_positive r _ u
  have hreal : Matrix.trace X = (p : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  change Matrix.trace (((p⁻¹ : ℝ) : ℂ) • X) = 1
  rw [Matrix.trace_smul, hreal, smul_eq_mul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hp.ne', Complex.ofReal_one]

theorem afterPrefix_weight (C : PositiveEndChain A (Bonds.uniform L d hd))
    (hC : C.IsNormalized) {r k : ℕ} (h : r+k ≤ L) (u : Word A r)
    (c : ℝ) (hc : 0 ≤ c) (v : Word A k) :
    (C.afterPrefix h u c hc).weight v =
      c * C.prefixDistribution hC (r+k) h (joinWords u v) := by
  unfold weight
  rw [(C.afterPrefix h u c hc).reachedLast_eq_forward]
  have he := C.afterPrefix_forward h u c hc k le_rfl v
  change (Matrix.trace (1 * (C.afterPrefix h u c hc).forward k le_rfl v)).re = _
  rw [Matrix.one_mul, he]
  change (Matrix.trace ((c : ℂ) • (show Square d from C.forward (r+k) h (joinWords u v)))).re =
      c * (Matrix.trace (show Square d from C.forward (r+k) h (joinWords u v))).re
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The conditional probability of the following block is realized by the suffix
of the LPS, starting from its normalized conditioned state. -/
theorem afterPrefix_weight_conditional (C : PositiveEndChain A (Bonds.uniform L d hd))
    (hC : C.IsNormalized) {r k : ℕ} (h : r+k ≤ L) (u : Word A r)
    (hp : 0 < C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u) (v : Word A k) :
    (C.afterPrefix h u (C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u)⁻¹
      (inv_nonneg.mpr hp.le)).weight v =
      C.prefixDistribution hC (r+k) h (joinWords u v) /
        C.prefixDistribution hC r ((Nat.le_add_right _ _).trans h) u := by
  rw [afterPrefix_weight, div_eq_mul_inv, mul_comm]

end PositiveEndChain
end FiniteMemory.Chains
