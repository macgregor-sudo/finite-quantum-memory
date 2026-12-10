module

public import FiniteMemory.Twelve.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
Step 2 of the proof of Theorem 6.9, part 2: constant rank and graph form.

From a psd family `G` of matrices that is differentiable at a point and has constant rank `j`
near it, this file builds the graph form `G = U [1;Z] C [1;Z]* U*` of `RegularPoint`, with `Z`
differentiable, `Z(0) = 0` and `C(0)` positive definite, through a Schur-complement rank
criterion. Rank is lower semicontinuous, so a maximal-rank point of a continuous family has a
neighborhood of constant rank.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RegularAux

open Matrix Filter Topology
open scoped Matrix ComplexOrder

/-! ### Lower semicontinuity of rank and a constant-rank neighborhood -/

theorem isOpen_le_rank (k r : ℕ) : IsOpen {M : Matrix (Fin k) (Fin k) ℂ | r ≤ M.rank} := by
  let Φ : (Fin k → Fin k → ℂ) →ₗ[ℂ] ((Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) :=
    (LinearMap.toContinuousLinearMap :
        ((Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      (Matrix.toLin' : Matrix (Fin k) (Fin k) ℂ ≃ₗ[ℂ] _).toLinearMap
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hM : ∀ M : Matrix (Fin k) (Fin k) ℂ,
      ((Φ M : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)) =
        M.mulVecLin := fun M => rfl
  have h := (isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := Fin k → ℂ) (F := Fin k → ℂ) r).preimage hΦ
  have hset : {M : Matrix (Fin k) (Fin k) ℂ | r ≤ M.rank} =
      (Φ ⁻¹' {f : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) |
        (r : Cardinal) ≤ (f : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)).rank} :
        Set (Fin k → Fin k → ℂ)) := by
    ext M
    change r ≤ M.rank ↔ (r : Cardinal) ≤ ((Φ M : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) :
      (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ)).rank
    rw [hM, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
    rfl
  rw [hset]
  exact h

variable {E : Type*} [NormedAddCommGroup E]

/-- A point of maximal rank of a family continuous on an open set has a neighborhood of
constant rank. -/
theorem exists_const_rank {k : ℕ} {X : E → Matrix (Fin k) (Fin k) ℂ} {V : Set E} (hV : IsOpen V)
    (hne : V.Nonempty) (hX : ContinuousOn X V) :
    ∃ z₁ ∈ V, ∃ W : Set E, IsOpen W ∧ z₁ ∈ W ∧ W ⊆ V ∧ ∀ z ∈ W, (X z).rank = (X z₁).rank := by
  classical
  let P : ℕ → Prop := fun n => ∃ z ∈ V, n ≤ (X z).rank
  have hP0 : P 0 := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz, Nat.zero_le _⟩
  obtain ⟨z₁, hz₁, hjz⟩ : P (Nat.findGreatest P k) := Nat.findGreatest_spec (Nat.zero_le k) hP0
  have hmax : ∀ z ∈ V, (X z).rank ≤ Nat.findGreatest P k := fun z hz =>
    Nat.le_findGreatest ((X z).rank_le_width) ⟨z, hz, le_rfl⟩
  have hz1 : (X z₁).rank = Nat.findGreatest P k := le_antisymm (hmax z₁ hz₁) hjz
  refine ⟨z₁, hz₁, V ∩ X ⁻¹' {M | Nat.findGreatest P k ≤ M.rank},
    hX.isOpen_inter_preimage hV (isOpen_le_rank k _), ⟨hz₁, hjz⟩, Set.inter_subset_left,
    fun z hz => ?_⟩
  rw [hz1]
  exact le_antisymm (hmax z hz.1) hz.2

/-! ### Spectral block form -/

theorem exists_unitary_diag {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    ∃ U ∈ unitaryGroup (Fin k) ℂ, ∃ ev : Fin k → ℝ,
      A = U * diagonal (fun i => (ev i : ℂ)) * star U ∧
      ((∀ i j, (A i j).im = 0) → ∀ i j, (U i j).im = 0) := by
  by_cases hr : ∀ i j, (A i j).im = 0
  · let f := algebraMap ℝ ℂ
    let Ar : Matrix (Fin k) (Fin k) ℝ := A.map Complex.re
    have hAr : Ar.IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, map_apply, star_trivial, Ar]
      rw [← hA.apply i j]
      simp
    have hAeq : A = Ar.map f := by
      ext i j
      apply Complex.ext
      · simp [Ar, f]
      · simp [Ar, f, hr i j]
    have hspec := hAr.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    set Ur : Matrix (Fin k) (Fin k) ℝ := (hAr.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
    have hUr : Ur * star Ur = 1 := Matrix.mem_unitaryGroup_iff.mp hAr.eigenvectorUnitary.2
    have hstar : (star Ur).map f = star (Ur.map f) := by
      change Urᴴ.map f = (Ur.map f)ᴴ
      exact conjTranspose_map f fun a => by simp [f]
    refine ⟨Ur.map f, ?_, hAr.eigenvalues, ?_, fun _ i j => by simp [f]⟩
    · rw [Matrix.mem_unitaryGroup_iff, ← hstar, ← Matrix.map_mul, hUr]
      exact Matrix.map_one _ (map_zero f) (map_one f)
    · rw [hAeq]
      refine (congrArg (fun M => Matrix.map M f) hspec).trans ?_
      rw [Matrix.map_mul, Matrix.map_mul, hstar, diagonal_map (map_zero f)]
      congr 3
  · refine ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, hA.eigenvalues, ?_,
      fun h => absurd h hr⟩
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    rfl

/-- Reorder the nonzero eigenvalues of a psd matrix to the front. -/
theorem exists_block_form {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.PosSemidef)
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U ∈ unitaryGroup (Fin k) ℂ) (ev : Fin k → ℝ)
    (hdiag : A = U * diagonal (fun i => (ev i : ℂ)) * star U) :
    ∃ (j m : ℕ) (e : Fin k ≃ Fin j ⊕ Fin m) (d : Fin j → ℝ), (∀ a, 0 < d a) ∧
      A = U * (fromBlocks (diagonal fun a => (d a : ℂ)) 0 0 0).submatrix e e * star U := by
  classical
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hD : (diagonal fun i => (ev i : ℂ)) = star U * A * U := by
    rw [hdiag]
    simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hev : ∀ i, 0 ≤ ev i := by
    have hpsd : (diagonal fun i => (ev i : ℂ)).PosSemidef := by
      rw [hD]
      have := hA.conjTranspose_mul_mul_same U
      simpa [Matrix.star_eq_conjTranspose] using this
    intro i
    have := posSemidef_diagonal_iff.mp hpsd i
    exact_mod_cast this
  let p : Fin k → Prop := fun i => ev i ≠ 0
  let e : Fin k ≃ Fin (Fintype.card {i // p i}) ⊕ Fin (Fintype.card {i // ¬ p i}) :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  let d : Fin (Fintype.card {i // p i}) → ℝ := fun a => ev ((Fintype.equivFin {i // p i}).symm a).1
  refine ⟨_, _, e, d, fun a => lt_of_le_of_ne (hev _) (((Fintype.equivFin {i // p i}).symm a).2).symm, ?_⟩
  have hblock : (fromBlocks (diagonal fun a => (d a : ℂ)) 0 0 0).submatrix e e =
      diagonal fun i => (ev i : ℂ) := by
    rw [show (0 : Matrix (Fin (Fintype.card {i // ¬ p i})) (Fin (Fintype.card {i // ¬ p i})) ℂ) =
      diagonal 0 from diagonal_zero.symm, fromBlocks_diagonal, submatrix_diagonal_equiv]
    congr 1
    funext i
    by_cases h : p i
    · simp [e, d, Equiv.sumCompl_symm_apply_of_pos h]
    · simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h,
        Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Pi.zero_apply]
      simp only [p, not_not] at h
      simp [h]
  rw [hblock]
  exact hdiag

/-! ### A Schur-complement rank criterion -/

theorem schur_eq_of_rank_le {j m : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) (B : Matrix (Fin j) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin j) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (hA : A.det ≠ 0)
    (hr : (fromBlocks A B C D).rank ≤ j) : D = C * A⁻¹ * B := by
  classical
  by_contra hne
  obtain ⟨a, b, hab⟩ : ∃ a b, D a b ≠ (C * A⁻¹ * B) a b := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  have : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
  let r : Fin j ⊕ Unit → Fin j ⊕ Fin m := Sum.elim Sum.inl fun _ => Sum.inr a
  let c : Fin j ⊕ Unit → Fin j ⊕ Fin m := Sum.elim Sum.inl fun _ => Sum.inr b
  have hsub : (fromBlocks A B C D).submatrix r c =
      fromBlocks A (B.submatrix id fun _ => b) (C.submatrix (fun _ => a) id)
        (of fun _ _ => D a b) := by
    ext i i'
    rcases i with i | i <;> rcases i' with i' | i' <;> rfl
  have hdet : ((fromBlocks A B C D).submatrix r c).det ≠ 0 := by
    rw [hsub, det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (n := Unit)]
    refine mul_ne_zero hA ?_
    have hent : (((of fun _ _ => D a b : Matrix Unit Unit ℂ)) - C.submatrix (fun _ : Unit => a) id * A⁻¹ *
        B.submatrix id (fun _ : Unit => b)) default default = D a b - (C * A⁻¹ * B) a b := by
      simp [Matrix.mul_apply]
    rw [hent, sub_ne_zero]
    exact hab
  have hrank := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hle := rank_submatrix_le (fromBlocks A B C D) r c
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hrank
  omega

/-! ### Entrywise closure in a ring of scalar functions

Differentiability at a point and realness everywhere are both properties of the entries that
are closed under sums and products, so one argument serves both: a subring `S` of `E → ℂ`. -/

section Entrywise

variable {E : Type*}

/-- Every entry of the matrix family `M` lies in `S`. -/
def EntIn (S : Subring (E → ℂ)) {n p : Type*} (M : E → Matrix n p ℂ) : Prop :=
  ∀ i j, (fun z => M z i j) ∈ S

variable {S : Subring (E → ℂ)}

theorem EntIn.mul {n p q : Type*} [Fintype p] {M : E → Matrix n p ℂ} {N : E → Matrix p q ℂ}
    (hM : EntIn S M) (hN : EntIn S N) : EntIn S (fun z => M z * N z) := by
  intro i j
  have : (fun z => (M z * N z) i j) = ∑ l, (fun z => M z i l) * (fun z => N z l j) := by
    funext z
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]
  rw [this]
  exact S.sum_mem fun l _ => S.mul_mem (hM i l) (hN l j)

theorem EntIn.det {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ}
    (hM : EntIn S M) : (fun z => (M z).det) ∈ S := by
  have : (fun z => (M z).det) = ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : E → ℂ) * ∏ i, (fun z => M z (σ i) i) := by
    funext z
    simp only [Matrix.det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply,
      Pi.intCast_apply]
  rw [this]
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => hM _ _)

theorem EntIn.updateRow {n p : Type*} [DecidableEq n] {M : E → Matrix n p ℂ} (hM : EntIn S M)
    (j : n) (b : p → ℂ) (hb : ∀ l, (fun _ : E => b l) ∈ S) :
    EntIn S (fun z => (M z).updateRow j b) := by
  intro i l
  by_cases h : i = j
  · subst h
    simpa only [updateRow_self] using hb l
  · simpa only [updateRow_ne h] using hM i l

theorem EntIn.inv {n : Type*} [Fintype n] [DecidableEq n] {M : E → Matrix n n ℂ}
    (hM : EntIn S M) (hinv : (fun z => Ring.inverse (M z).det) ∈ S) :
    EntIn S (fun z => (M z)⁻¹) := by
  intro i j
  have : (fun z => (M z)⁻¹ i j) =
      (fun z => Ring.inverse (M z).det) * fun z => ((M z).updateRow j (Pi.single i 1)).det := by
    funext z
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply,
      Pi.mul_apply]
  rw [this]
  refine S.mul_mem hinv (EntIn.det (hM.updateRow j _ fun l => ?_))
  by_cases h : l = i
  · subst h
    convert S.one_mem using 1
    funext z
    simp
  · convert S.zero_mem using 1
    funext z
    simp [h]

/-- Real-valued functions. -/
def realFunSubring : Subring (E → ℂ) where
  carrier := {f | ∀ z, (f z).im = 0}
  mul_mem' {_ _} ha hb z := by simp [Complex.mul_im, ha z, hb z]
  one_mem' z := by simp
  add_mem' {_ _} ha hb z := by simp [ha z, hb z]
  zero_mem' z := by simp
  neg_mem' {_} ha z := by simp [ha z]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Functions differentiable at `x`. -/
def diffSubring (x : E) : Subring (E → ℂ) where
  carrier := {f | DifferentiableAt ℝ f x}
  mul_mem' {_ _} ha hb := DifferentiableAt.mul (𝕜 := ℝ) ha hb
  one_mem' := differentiableAt_const _
  add_mem' {_ _} ha hb := DifferentiableAt.add ha hb
  zero_mem' := differentiableAt_const _
  neg_mem' {_} ha := DifferentiableAt.neg ha

end Entrywise

/-! ### Graph form -/

/-- A psd family, differentiable at `0`, whose rank near `0` does not exceed its rank at `0`,
is in graph form near `0` after a unitary change of basis; real families give real data. -/
theorem exists_graph_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (G : E → Matrix (Fin k) (Fin k) ℂ)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun z => G z i j) 0)
    (hpsd : ∀ᶠ z in 𝓝 0, (G z).PosSemidef ∧ (G z).rank ≤ (G 0).rank)
    (hne : G 0 ≠ 0) :
    ∃ (j m : ℕ) (e : Fin k ≃ Fin j ⊕ Fin m) (U : Matrix (Fin k) (Fin k) ℂ)
      (Z : E → Matrix (Fin m) (Fin j) ℂ) (C : E → Matrix (Fin j) (Fin j) ℂ),
      1 ≤ j ∧ U ∈ unitaryGroup (Fin k) ℂ ∧ Z 0 = 0 ∧
      (∀ i l, DifferentiableAt ℝ (fun z => Z z i l) 0) ∧
      (∀ i l, ContinuousAt (fun z => C z i l) 0) ∧ (C 0).PosDef ∧
      (∀ᶠ z in 𝓝 0, G z = U * (graphMatrix (Z z) (C z)).submatrix e e * Uᴴ) ∧
      ((∀ z i l, (G z i l).im = 0) →
        (∀ i l, (U i l).im = 0) ∧ (∀ z i l, (Z z i l).im = 0) ∧ ∀ z i l, (C z i l).im = 0) := by
  classical
  obtain ⟨hpsd0, -⟩ := hpsd.self_of_nhds
  obtain ⟨U, hU, ev, hdiag, hUreal⟩ := exists_unitary_diag (G 0) hpsd0.isHermitian
  obtain ⟨j, m, e, d, hd, hform⟩ := exists_block_form (G 0) hpsd0 U hU ev hdiag
  set Mb : Matrix (Fin j ⊕ Fin m) (Fin j ⊕ Fin m) ℂ :=
    fromBlocks (diagonal fun a => (d a : ℂ)) 0 0 0 with hMb
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUU' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  let N : E → Matrix (Fin j ⊕ Fin m) (Fin j ⊕ Fin m) ℂ :=
    fun z => (star U * G z * U).submatrix e.symm e.symm
  have hconj : ∀ M : Matrix (Fin k) (Fin k) ℂ, star U * (U * M * star U) * U = M := by
    intro M
    simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hN0 : N 0 = Mb := by
    change (star U * G 0 * U).submatrix e.symm e.symm = Mb
    rw [hform, hconj, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  -- `j ≥ 1`
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exfalso
      subst h
      apply hne
      have h0 : Mb = 0 := by
        ext (i | i) (l | l)
        · exact i.elim0
        · exact i.elim0
        · exact l.elim0
        · simp [hMb]
      rw [hform, h0]
      simp
    · exact h
  -- the rank at `0` is at most `j`
  have hrankMb : Mb.rank ≤ j := by
    have hfac : Mb = fromRows (1 : Matrix (Fin j) (Fin j) ℂ) (0 : Matrix (Fin m) (Fin j) ℂ) *
        fromCols (diagonal fun a => (d a : ℂ)) (0 : Matrix (Fin j) (Fin m) ℂ) := by
      ext (i | i) (l | l) <;> simp [hMb, Matrix.mul_apply, Matrix.one_apply]
    rw [hfac]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin j).le)
  have hUdet : IsUnit U.det := isUnit_det_of_right_inverse hUU'
  have hUsdet : IsUnit (star U).det := isUnit_det_of_right_inverse hUU
  have hrankN : ∀ z, (N z).rank = (G z).rank := by
    intro z
    change ((star U * G z * U).submatrix e.symm e.symm).rank = _
    rw [rank_submatrix, rank_mul_eq_left_of_isUnit_det _ _ hUdet,
      rank_mul_eq_right_of_isUnit_det _ _ hUsdet]
  -- blocks
  let A : E → Matrix (Fin j) (Fin j) ℂ := fun z => (N z).toBlocks₁₁
  let B : E → Matrix (Fin j) (Fin m) ℂ := fun z => (N z).toBlocks₁₂
  let Cb : E → Matrix (Fin m) (Fin j) ℂ := fun z => (N z).toBlocks₂₁
  let D : E → Matrix (Fin m) (Fin m) ℂ := fun z => (N z).toBlocks₂₂
  have hNblocks : ∀ z, N z = fromBlocks (A z) (B z) (Cb z) (D z) := fun z =>
    (fromBlocks_toBlocks (N z)).symm
  have hNherm : ∀ᶠ z in 𝓝 0, (N z)ᴴ = N z := hpsd.mono fun z hz => by
    change ((star U * G z * U).submatrix e.symm e.symm)ᴴ = (star U * G z * U).submatrix e.symm e.symm
    rw [conjTranspose_submatrix]
    congr 1
    simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      hz.1.isHermitian.eq, Matrix.mul_assoc]
  have hblk : ∀ᶠ z in 𝓝 0, (A z)ᴴ = A z ∧ (Cb z)ᴴ = B z := hNherm.mono fun z hz => by
    rw [hNblocks z, fromBlocks_conjTranspose, fromBlocks_inj] at hz
    exact ⟨hz.1, hz.2.1⟩
  -- entrywise data, for a general subring
  have hent : ∀ S : Subring (E → ℂ), EntIn S G → (∀ i l, (fun _ : E => U i l) ∈ S) →
      (∀ i l, (fun _ : E => star U i l) ∈ S) → EntIn S A ∧ EntIn S Cb := by
    intro S hG hU1 hU2
    have hN : EntIn S N := fun i l =>
      ((EntIn.mul (EntIn.mul (S := S) (M := fun _ => star U) hU2 hG)
        (N := fun _ => U) hU1)) (e.symm i) (e.symm l)
    exact ⟨fun i l => hN (Sum.inl i) (Sum.inl l), fun i l => hN (Sum.inr i) (Sum.inl l)⟩
  obtain ⟨hAd, hCbd⟩ := hent (diffSubring 0) hdiff (fun _ _ => differentiableAt_const _)
    (fun _ _ => differentiableAt_const _)
  have hdetA0 : (A 0).det ≠ 0 := by
    change (N 0).toBlocks₁₁.det ≠ 0
    rw [hN0, hMb, toBlocks_fromBlocks₁₁, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (hd a).ne'
  have hdetd : DifferentiableAt ℝ (fun z => (A z).det) 0 := EntIn.det hAd
  have hdet_ev : ∀ᶠ z in 𝓝 0, (A z).det ≠ 0 := hdetd.continuousAt.eventually_ne hdetA0
  have hschur : ∀ᶠ z in 𝓝 0, D z = Cb z * (A z)⁻¹ * B z := by
    filter_upwards [hpsd, hdet_ev] with z hz hdz
    refine schur_eq_of_rank_le (A z) (B z) (Cb z) (D z) hdz ?_
    rw [← hNblocks z, hrankN z]
    refine hz.2.trans ?_
    rw [← hrankN 0, hN0]
    exact hrankMb
  have hgraph : ∀ᶠ z in 𝓝 0, graphMatrix (Cb z * (A z)⁻¹) (A z) = N z := by
    filter_upwards [hblk, hdet_ev, hschur] with z hz hdz hsz
    have hu : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hdz
    have hZH : (Cb z * (A z)⁻¹)ᴴ = (A z)⁻¹ * B z := by
      rw [conjTranspose_mul, conjTranspose_nonsing_inv, hz.1, hz.2]
    rw [hNblocks z, graphMatrix, hZH]
    refine fromBlocks_inj.mpr ⟨rfl, ?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    · rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
    · rw [Matrix.mul_assoc (Cb z), nonsing_inv_mul _ hu, Matrix.mul_one, hsz, Matrix.mul_assoc]
  refine ⟨j, m, e, U, fun z => Cb z * (A z)⁻¹, A, hj, hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (N 0).toBlocks₂₁ * _ = 0
    rw [hN0, hMb, toBlocks_fromBlocks₂₁, Matrix.zero_mul]
  · exact EntIn.mul hCbd (EntIn.inv hAd (DifferentiableAt.inverse hdetd
      (isUnit_iff_ne_zero.mpr hdetA0)))
  · exact fun i l => (hAd i l).continuousAt
  · change (N 0).toBlocks₁₁.PosDef
    rw [hN0, hMb, toBlocks_fromBlocks₁₁]
    exact posDef_diagonal_iff.mpr fun a => by exact_mod_cast hd a
  · filter_upwards [hgraph] with z hz
    rw [hz]
    change G z = U * ((star U * G z * U).submatrix e.symm e.symm).submatrix e e * Uᴴ
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id, ← star_eq_conjTranspose]
    simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  · intro hr
    have hU0 : ∀ i l, (U i l).im = 0 := hUreal fun i l => hr 0 i l
    obtain ⟨hAr, hCbr⟩ := hent realFunSubring (fun i l z => hr z i l) (fun i l _ => hU0 i l)
      (fun i l _ => by simp [Matrix.star_apply, hU0 l i])
    have hinv : (fun z => Ring.inverse (A z).det) ∈ (realFunSubring : Subring (E → ℂ)) := by
      intro z
      have h := EntIn.det hAr z
      simp only at h
      simp [Ring.inverse_eq_inv', Complex.inv_im, h]
    have hZr := EntIn.mul hCbr (EntIn.inv hAr hinv)
    exact ⟨hU0, fun z i l => hZr i l z, fun z i l => hAr i l z⟩

end FiniteMemory.Twelve.RegularAux
