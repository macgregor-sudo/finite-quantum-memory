module

public import FiniteMemory.Discussion.ComplexConeHighestWeights
public import TauCeti.Algebra.Lie.GeneralLinear.Borel
public import Mathlib.Algebra.Lie.LieTheorem

/-! A highest vector in the maximal weight space of a weakly ordered type-A diagonal. -/

@[expose] public section
noncomputable section

open scoped BigOperators Matrix
open Module LieAlgebra LieAlgebra.SpecialLinear LieModule TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.HermitianMatrixCoordinates

variable {r : ℕ}
local notation "I" => Fin (r+2)
local notation "SL" => sl I ℂ
local notation "T" => specialLinearDiagonalCartan (r+1) ℂ
local notation "M" => Matrix I I ℂ
/-- The usual upper triangular Borel inside special linear matrices. -/
abbrev typeAUpperBorel (s : ℕ) : LieSubalgebra ℂ (sl (Fin (s+2)) ℂ) :=
  (upperTriangular ℂ (Fin (s+2))).comap (sl (Fin (s+2)) ℂ).incl

local notation "B" => typeAUpperBorel r

private theorem typeADiag_lie_single (d : I → ℝ) (D : SL)
    (hD : D.val = Matrix.diagonal (fun i => (d i : ℂ)))
    (i j : I) (hij : i ≠ j) : ⁅D, single i j hij (1 : ℂ)⁆ =
      ((d i - d j : ℝ) : ℂ) • single i j hij (1 : ℂ) := by
  apply Subtype.ext
  change D.val * Matrix.single i j (1 : ℂ) - Matrix.single i j 1 * D.val = _
  rw [hD]
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single,Matrix.smul_apply,ha,hb,Complex.ofReal_sub]

private theorem typeABorel_eq_diag_add_sum (A : B) :
    ∃ D : T, ∃ (O : I → I → SL), A.val = D.val + ∑ i, ∑ j, O i j ∧
      ∀ i j, (∃ hij : i < j, O i j = A.val.val i j • single i j hij.ne (1 : ℂ)) ∨ O i j = 0 := by
  have htr : (∑ i, A.val.val i i) = 0 := A.val.property
  let D' : SL := ⟨Matrix.diagonal (fun i => A.val.val i i), (Matrix.trace_diagonal _).trans htr⟩
  let D : T := ⟨D',(mem_specialLinearDiagonalCartan_iff _ _ _).mpr (Matrix.isDiag_diagonal _)⟩
  let O (i j : I) : SL := if hij : i < j then A.val.val i j • single i j hij.ne (1 : ℂ) else 0
  have hu : ∀ i j, j < i → A.val.val i j = 0 := mem_upperTriangular_iff.mp A.property
  have hO (i j : I) : (O i j).val = Matrix.single i j ((A.val.val-D'.val) i j) := by
    by_cases hij : i < j
    · simp only [O,dite_eq_left hij]
      change (A.val.val i j) • Matrix.single i j (1 : ℂ) = _
      rw [Matrix.sub_apply,show D'.val i j = 0 from Matrix.diagonal_apply_ne _ hij.ne,sub_zero]
      ext a b
      by_cases h₁ : i = a <;> by_cases h₂ : j = b <;> simp [Matrix.single,h₁,h₂]
    · simp only [O,dite_eq_right hij]
      rcases (not_lt.mp hij).lt_or_eq with h | rfl
      · simp [Matrix.sub_apply,D',Matrix.diagonal_apply_ne _ h.ne.symm,hu i j h]
      · simp [Matrix.sub_apply,D']
  refine ⟨D,O,?_,fun i j => ?_⟩
  · apply Subtype.ext
    change A.val.val = (D'.val + (∑ i, ∑ j, O i j : SL).val)
    change A.val.val = D'.val + (SL).incl (∑ i, ∑ j, O i j : SL)
    simp_rw [map_sum]
    change A.val.val = D'.val + ∑ i, ∑ j, (O i j).val
    simp_rw [hO]
    rw [← Matrix.matrix_eq_sum_single (A.val.val-D'.val)]
    abel
  · by_cases hij : i < j
    · exact Or.inl ⟨hij,dite_eq_left hij⟩
    · exact Or.inr (dite_eq_right hij)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A top eigenvalue at any weakly decreasing real diagonal is realized by an ordinary
standard highest vector, even if the eigenspace has multiplicity. -/
theorem typeA_highestVector_of_topDiagonal (s : SL →ₗ⁅ℂ⁆ End ℂ V) (D : T) (d : I → ℝ)
    (hD : D.val.val = Matrix.diagonal (fun i => (d i : ℂ))) (hd : Antitone d) (a : ℝ)
    (ha : (s D.val).HasEigenvalue (a : ℂ))
    (htop : ∀ z : ℂ, (s D.val).HasEigenvalue z → z.re ≤ a) :
    ∃ (μ : Module.Dual ℂ T) (v : V), v ≠ 0 ∧ μ D = (a : ℂ) ∧
      (∀ H : T, s H.val v = μ H • v) ∧
      ∀ (i j : I) (hij : i < j), s (single i j hij.ne (1 : ℂ)) v = 0 := by
  let W := (s D.val).eigenspace (a : ℂ)
  have hstab (A : B) (v : V) (hv : v ∈ W) : s A.val v ∈ W := by
    have heig : s D.val v = (a : ℂ) • v := End.mem_eigenspace_iff.mp hv
    obtain ⟨H,O,hA,hO⟩ := typeABorel_eq_diag_add_sum A
    have hH : s H.val v ∈ W := by
      have hdH : ⁅D.val,H.val⁆ = 0 := by
        apply Subtype.ext
        have hh : H.val.val.IsDiag := (mem_specialLinearDiagonalCartan_iff _ _ _).mp H.property
        change D.val.val * H.val.val - H.val.val * D.val.val = 0
        rw [hD,← hh.diagonal_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
        apply sub_eq_zero.mpr
        congr 1
        funext i
        exact mul_comm _ _
      have he := LinearMap.congr_fun (s.map_lie D.val H.val) v
      rw [hdH,map_zero,LinearMap.zero_apply] at he
      change 0 = s D.val (s H.val v) - s H.val (s D.val v) at he
      apply End.mem_eigenspace_iff.mpr
      rw [heig,map_smul] at he
      exact sub_eq_zero.mp he.symm
    have hs (i j : I) (hij : i < j) : s (single i j hij.ne (1 : ℂ)) v ∈ W := by
      let X := single i j hij.ne (1 : ℂ)
      let q : ℝ := d i-d j
      have hq : 0 ≤ q := sub_nonneg.mpr (hd hij.le)
      have he := LinearMap.congr_fun (s.map_lie D.val X) v
      rw [typeADiag_lie_single d D.val hD i j hij.ne,map_smul] at he
      change (q : ℂ) • s X v = s D.val (s X v) - s X (s D.val v) at he
      rw [heig,map_smul] at he
      have hraise : s D.val (s X v) = ((a : ℂ)+(q : ℂ)) • s X v := by
        rw [add_smul]
        exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)
      by_cases hz : q = 0
      · apply End.mem_eigenspace_iff.mpr
        simpa [hz] using hraise
      · have hzero : s X v = 0 := by
          by_contra hn
          have h := htop ((a : ℂ)+(q : ℂ)) (End.hasEigenvalue_of_hasEigenvector
            ⟨End.mem_eigenspace_iff.mpr hraise,hn⟩)
          simp only [Complex.add_re,Complex.ofReal_re] at h
          exact hz (le_antisymm (by linarith) hq)
        rw [hzero]
        exact W.zero_mem
    rw [hA,map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply]
    refine W.add_mem hH (W.sum_mem fun i _ => ?_)
    rw [map_sum,LinearMap.sum_apply]
    refine W.sum_mem fun j _ => ?_
    rcases hO i j with ⟨hij,hijO⟩ | h
    · rw [hijO,map_smul,LinearMap.smul_apply]
      exact W.smul_mem _ (hs i j hij)
    · rw [h,map_zero,LinearMap.zero_apply]
      exact W.zero_mem
  let p : B →ₗ⁅ℂ⁆ End ℂ W :=
    { toFun := fun A => LinearMap.codRestrict W ((s A.val).comp W.subtype) fun v => hstab A v.val v.property
      map_add' A H := by apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun (s.map_add A.val H.val) v.val
      map_smul' t A := by apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun (s.map_smul t A.val) v.val
      map_lie' {A H} := by apply LinearMap.ext; intro v; apply Subtype.ext; exact LinearMap.congr_fun (s.map_lie A.val H.val) v.val }
  let f : B →ₗ⁅ℂ⁆ upperTriangular ℂ I :=
    { toFun := fun A => ⟨A.val.val,A.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  have hf : Function.Injective f := fun A H h =>
    Subtype.ext (Subtype.ext (congrArg (fun X : upperTriangular ℂ I => X.val) h))
  let : LieAlgebra.IsSolvable B := hf.lieAlgebra_isSolvable
  let : LieRingModule B W := LieRingModule.compLieHom W p
  let : LieModule ℂ B W := LieModule.compLieHom W p
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ha
  obtain ⟨χ,hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ B W
  let : Nontrivial (weightSpace W χ) := hχ
  obtain ⟨w,hw⟩ := exists_ne (0 : weightSpace W χ)
  let v : V := w.val.val
  have hv : v ≠ 0 := fun h => hw (Subtype.ext (Subtype.ext h))
  have hV (A : B) : s A.val v = χ A • v := by
    exact congrArg Subtype.val (((mem_weightSpace χ w.val).mp w.property) A)
  let diagB : T →ₗ[ℂ] B := (T).incl.toLinearMap.codRestrict (B).toSubmodule (fun H => by
    apply mem_upperTriangular_iff.mpr
    have hH := (mem_specialLinearDiagonalCartan_iff _ _ _).mp H.property
    exact fun i j h => hH h.ne.symm)
  let μ := χ.comp diagB
  have hdV (H : T) : s H.val v = μ H • v := hV (diagB H)
  have hae : μ D = (a : ℂ) := by
    have hvd := End.mem_eigenspace_iff.mp w.val.property
    have he := (hdV D).symm.trans hvd
    exact (smul_left_injective ℂ hv) he
  refine ⟨μ,v,hv,hae,hdV,? _⟩
  intro i j hij
  let x : SL := single i j hij.ne (1 : ℂ)
  let y : SL := singleSubSingle i j (1 : ℂ)
  let X : B := ⟨x,mem_upperTriangular_iff.mpr (fun a b h => by
    change Matrix.single i j (1 : ℂ) a b = 0
    have hf : ¬ (i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩; exact h.not_gt hij
    simp [Matrix.single,hf])⟩
  let Y : B := ⟨y,mem_upperTriangular_iff.mpr (fun a b h => by
    change (Matrix.single i i (1 : ℂ) - Matrix.single j j 1 : M) a b = 0
    have hz (k : I) : ¬ (k = a ∧ k = b) := by rintro ⟨rfl,rfl⟩; exact h.false
    simp [Matrix.single,hz])⟩
  have h := LinearMap.congr_fun (s.map_lie y x) v
  rw [(elementarySl2 hij.ne).lie_h_e_nsmul,map_nsmul] at h
  change (2 : ℕ) • s x v = s y (s x v) - s x (s y v) at h
  have hx : s x v = χ X • v := hV X
  have hy : s y v = χ Y • v := hV Y
  have hc : s y (s x v) - s x (s y v) = 0 := by
    rw [hx,hy,map_smul,map_smul,hx,hy,smul_smul,smul_smul,mul_comm (χ X) (χ Y),sub_self]
  have hz : (2 : ℂ) • s x v = 0 := by
    rw [two_smul]
    simpa only [two_nsmul] using h.trans hc
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end FiniteMemory.HermitianMatrixCoordinates
