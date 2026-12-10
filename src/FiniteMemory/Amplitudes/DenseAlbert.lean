module

public import FiniteMemory.Albert.MenuLie
public import FiniteMemory.Albert.SlotGeneration
public import FiniteMemory.Chains.PaddedUnits
public import FiniteMemory.Jordan.NativeInnerDerivations
public import FiniteMemory.Jordan.NativeCubicZariski
public import FiniteMemory.Tools.Vandermonde
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Tools FiniteMemory.Jordan Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Albert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Glennie.Albert)

theorem multiplication_mem_lie_of_exponential {R : Subgroup (End ℝ Glennie.Albert)ˣ}
    (x : Glennie.Albert) (hx : expEndUnit (Native.data.product.product x) ∈ R) :
    Native.data.product.product x ∈ relativeZariskiLieAlgebra b R := by
  let X := Native.data.product.product x
  have hsym : X.IsSymmetric := fun y z => by
    change inner ℝ (Native.data.product.product x y) z = inner ℝ y (Native.data.product.product x z)
    rw [Native.data.product.commutative x y,Native.data.associative_inner]
  apply (mem_relativeZariskiLieAlgebra b R _).mpr
  intro t
  apply relativeZariskiClosure_mono b (S := (R : Set _)) (R := Set.range fun n : ℤ => expEndUnit X ^ n) ?_
  · exact exp_smul_mem_relativeZariskiClosure_zpowers b (hsym.eigenvectorBasis rfl).toBasis X
      (hsym.eigenvalues rfl) (hsym.apply_eigenvectorBasis rfl) t
  · rintro _ ⟨n,rfl⟩
    exact R.zpow_mem hx n

theorem expEndUnit_nat_smul (X : End ℝ Glennie.Albert) (m : ℕ) :
    expEndUnit ((m : ℝ) • X) = expEndUnit X ^ m := by
  induction m with
  | zero => simp [expEndUnit_zero]
  | succ m ih => rw [Nat.cast_succ, expEndUnit_smul_add, ih,one_smul,pow_succ]

theorem menu_reducedLie_le_of_powers {α : Type*} (p : α → Albert)
    (hp : ∀ i, IsAtom (p i)) (hgen : GeneratesAlbert p)
    (R : Subgroup (End ℝ Glennie.Albert)ˣ) (c : α → ℝ) (hc : ∀ i, c i ≠ 0)
    (m : α → ℕ) (hm : ∀ i, m i ≠ 0)
    (hR : ∀ i, expEndUnit (centeredMultiplication (p i) (c i)) ^ m i ∈ R) :
    Native.data.reducedStructureLie ≤ relativeZariskiLieAlgebra b R := by
  let H := relativeZariskiLieAlgebra b R
  have hH (i) : centeredMultiplication (p i) 1 ∈ H := by
    let x := Native.coordinateEquiv (p i) - (1/3 : ℝ) • Native.data.unit
    let t := (m i : ℝ) * c i
    have ht : t ≠ 0 := mul_ne_zero (by exact_mod_cast hm i) (hc i)
    have hh := hR i
    rw [← expEndUnit_nat_smul] at hh
    have hx : expEndUnit (Native.data.product.product (t • x)) ∈ R := by
      simpa [centeredMultiplication,t,x,map_smul,smul_smul] using hh
    have hl := multiplication_mem_lie_of_exponential b _ hx
    rw [map_smul] at hl
    have h := H.smul_mem t⁻¹ hl
    simpa [centeredMultiplication,smul_smul,ht,x] using h
  intro Z hZ
  obtain ⟨D,x,hD,hx,rfl⟩ := Native.data.mem_reducedStructureLie.mp hZ
  apply H.add_mem
  · exact Native.derivations_le_of_contains_inner H (innerDerivations_mem_of_generates p hp hgen H hH) hD
  · simpa [Native.data.traceZeroPart_of_trace_zero hx] using centeredMultiplications_mem_of_generates p hp hgen H hH x

end FiniteMemory.Albert

namespace FiniteMemory.Chains

open FiniteMemory.Albert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Glennie.Albert)

theorem nineLetter_coneGroup_le_of_powers (R : Subgroup AlbertEndˣ)
    (m : NineLetter → ℕ) (hm : ∀ i, m i ≠ 0)
    (hR : ∀ i, nineLetterExponentUnit i ^ m i ∈ R) :
    Native.data.coneGroup ≤ relativeZariskiSubgroup b R := by
  apply Native.coneGroup_le_relativeZariskiSubgroup_of_lie b
  apply menu_reducedLie_le_of_powers b nineLetterAtom (fun i => (rationalFrames i.1).atoms i.2)
    rationalFrames_generate R (fun _ => nineLetterExponentScale) _ m hm hR
  intro i
  exact ne_of_gt (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

theorem nineLetter_coneGroup_le_recurrent_units {r : ℕ} {D : QuotientDatum r Glennie.Albert}
    (P : IntertwiningSemigroup D)
    (h : ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ t : ℝ, 0 < t →
      t • (hilbertFutureMap w).toLinearMap ∈ P.projected) :
    Native.data.coneGroup ≤ relativeZariskiSubgroup b P.units :=
  nineLetter_coneGroup_le_of_powers b P.units (fun _ => 6) (fun _ => by decide)
    (nineLetterExponentUnit_pow_six_mem_units P h)

end FiniteMemory.Chains

namespace FiniteMemory.Chains

open FiniteMemory.Albert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ Glennie.Albert)

theorem nineLetter_coneGroup_le_inter_of_powers (R : Subgroup AlbertEndˣ)
    (m : NineLetter → ℕ) (hm : ∀ i, m i ≠ 0)
    (hR : ∀ i, nineLetterExponentUnit i ^ m i ∈ R) :
    Native.data.coneGroup ≤ relativeZariskiSubgroup b (R ⊓ Native.data.coneGroup) :=
  nineLetter_coneGroup_le_of_powers b _ m hm fun i =>
    ⟨hR i,Native.data.coneGroup.pow_mem (nineLetterExp_mem_coneGroup i) _⟩

theorem nineLetter_coneGroup_le_recurrent_inter {r : ℕ} {D : QuotientDatum r Glennie.Albert}
    (P : IntertwiningSemigroup D)
    (h : ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ t : ℝ, 0 < t →
      t • (hilbertFutureMap w).toLinearMap ∈ P.projected) :
    Native.data.coneGroup ≤ relativeZariskiSubgroup b (P.units ⊓ Native.data.coneGroup) :=
  nineLetter_coneGroup_le_inter_of_powers b P.units (fun _ => 6) (fun _ => by decide)
    (nineLetterExponentUnit_pow_six_mem_units P h)

end FiniteMemory.Chains
