module

public import FiniteMemory.Chains.FutureQuotient
public import FiniteMemory.Corner.Support

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

open AlbertSequential

/-- Positive domination implies support inclusion, including for singular matrices. -/
theorem supported_of_dominated {d : ℕ} {X Y : Square d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hXY : (Y-X).PosSemidef) :
    let Q := (finiteSpectralSupport hY).support
    Q * X * Q = X := by
  let S := finiteSpectralSupport hY
  let P := 1 - S.support
  have hP : Pᴴ = P := FiniteSpectralSupport.complement_hermitian S
  have hYP : Y * P = 0 := S.effect_complement
  have hXP : X * P = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    apply mulVec_eq_zero_of_pos_bound hX hXY
    rw [Matrix.mulVec_mulVec, hYP, Matrix.zero_mulVec]
  have hPX : P * X = 0 := by
    have h := congrArg Matrix.conjTranspose hXP
    simpa only [Matrix.conjTranspose_mul, hP, hX.isHermitian.eq, Matrix.conjTranspose_zero] using h
  have hleft : S.support * X = X := by
    change (1 - S.support) * X = 0 at hPX
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hPX
  have hright : X * S.support = X := by
    change X * (1 - S.support) = 0 at hXP
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hXP
  change S.support * X * S.support = X
  rw [hleft, hright]

section

variable {A : Type*} [Fintype A] {d : ℕ}
variable {p : WordLaw A} {R : TwoSidedChoiData A d}

theorem biWordCP_singleton (hR : IsNormalizedFiniteCPModel R) (s : ℤ) (a : A) (X : Square d) :
    biWordCP R hR s [a] X = choiAction (R.2 s a) X := by
  change streamBranch (windowStream R s) 0 [a] X = _
  rw [streamBranch_singleton]
  congr 2
  change R.2 (s+0) a = R.2 s a
  rw [add_zero]

theorem biWordCP_singleton_dominated (hR : R ∈ twoSidedSet p d) (s : ℤ) (a : A) :
    (R.1 (s+1) - biWordCP R hR.1 s [a] (R.1 s)).PosSemidef := by
  classical
  rw [biWordCP_singleton]
  have hflow : (∑ a, choiAction (R.2 s a) (R.1 s)) = R.1 (s+1) := (hR.2 s).1
  rw [← hflow, ← Finset.sum_erase_add _ _ (Finset.mem_univ a), add_sub_cancel_right]
  apply Matrix.posSemidef_sum _
  intro b _
  exact (by
    rw [← biWordCP_singleton hR.1 s b]
    exact (biWordCP R hR.1 s [b]).positive ((hR.1.1 s).1))

/-- The state that the map of a particular word gives at the end of an interval is dominated by
the unread state at that end. -/
theorem biWordCP_dominated (hR : R ∈ twoSidedSet p d) (s : ℤ) (w : List A) :
    (R.1 (s+(w.length:ℤ)) - biWordCP R hR.1 s w (R.1 s)).PosSemidef := by
  induction w generalizing s with
  | nil =>
    change (R.1 (s+0) - R.1 s).PosSemidef
    rw [add_zero, sub_self]
    exact Matrix.PosSemidef.zero
  | cons a w ih =>
    have Step := biWordCP_singleton_dominated hR s a
    let M := biWordCP R hR.1 (s+1) w
    have hM := M.positive Step
    change (M.map (R.1 (s+1) - biWordCP R hR.1 s [a] (R.1 s))).PosSemidef at hM
    rw [map_sub] at hM
    have hTail := ih (s+1)
    have hE : s+((a::w).length:ℤ) = s+1+(w.length:ℤ) := by simp; omega
    rw [hE, show a::w = [a] ++ w from rfl, biWordCP_append]
    change (R.1 (s+1+(w.length:ℤ)) - M (biWordCP R hR.1 s [a] (R.1 s))).PosSemidef
    have hAdd := hTail.add hM
    convert hAdd using 1
    abel

theorem pastState_supported (hR : R ∈ twoSidedSet p d) (s : ℤ) (w : List A) :
    let Q := (finiteSpectralSupport (hR.1.1 s).1).support
    Q * pastState R hR.1 s w * Q = pastState R hR.1 s w := by
  have hX : (pastState R hR.1 s w).PosSemidef :=
    (biWordCP R hR.1 _ w).positive (hR.1.1 _).1
  have hDom := biWordCP_dominated hR (s-(w.length:ℤ)) w
  rw [sub_add_cancel] at hDom
  exact supported_of_dominated hX (hR.1.1 s).1 hDom

end
end FiniteMemory.Chains
