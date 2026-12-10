module

public import FiniteMemory.Twelve.FieldLifts.QuaternionicNine

/-!
Proposition 7.1, quaternionic lower bound: from the complex lower bound `12`
(`LowerBoundStatement`), every quaternionic psd lift of the Albert cone has size at least `7`.

Write `ℍ = ℂ ⊕ jℂ` (right `ℂ`-module) and let `E ∈ ℍ^{n×(2n-1)}` have columns `δ_a`
(`a < n`) and `δ_a j` (`a < n-1`); `Φ(X) = E X Eᴴ` maps `Herm_{2n-1}(ℂ)` real-linearly into
`Herm_n(ℍ)` and complex psd matrices to quaternionic psd ones (`X = Bᴴ B` gives a Gram matrix).
It is onto the quaternionic psd cone: a quaternionic psd `Y` is half of `Φ_full(χ Y)`, where
`χ Y ∈ Herm_{2n}(ℂ)` is the complex adjoint (psd, with the same quadratic form) and
`Φ_full` uses all `2n` columns, so `Y` is a sum of `w w*`; each quaternionic line `w ℍ` contains a
vector `w q` whose last coordinate is complex, i.e. `w q ∈ E ℂ^{2n-1}`, and
`w w* = |q|⁻² Φ(x x*)`. Pulling a quaternionic lift of size `n` back along `Φ`, intersected with
the Hermitian matrices, gives a complex lift of size `2n - 1`, so `12 ≤ 2n - 1` and `n ≥ 7`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.FieldLift

open AlbertSequential
open scoped BigOperators Matrix ComplexOrder

/-! ## `ℂ ⊂ ℍ` -/

/-- The embedding `ℂ → ℍ`, `x + y i ↦ x + y i`. -/
def cq : ℂ →+* Quaternion ℝ where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem cq_re (z : ℂ) : (cq z).re = z.re := rfl
@[simp] theorem cq_imI (z : ℂ) : (cq z).imI = z.im := rfl
@[simp] theorem cq_imJ (z : ℂ) : (cq z).imJ = 0 := rfl
@[simp] theorem cq_imK (z : ℂ) : (cq z).imK = 0 := rfl

theorem cq_star (z : ℂ) : cq (star z) = star (cq z) := by ext <;> simp

theorem cq_semiconj : Function.Semiconj cq star star := cq_star

theorem cq_smul (a : ℝ) (z : ℂ) : cq (a • z) = a • cq z := by ext <;> simp

/-! ## The map `Φ_E(X) = E X Eᴴ` -/

variable {n : ℕ} {κ : Type*} [Fintype κ]

def Phi (E : Matrix (Fin n) κ (Quaternion ℝ)) :
    Matrix κ κ ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) (Quaternion ℝ) where
  toFun X := E * X.map cq * Eᴴ
  map_add' X Y := by
    rw [Matrix.map_add cq (map_add cq), Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by
    have h : (a • X).map cq = a • X.map cq :=
      Matrix.ext fun i j => by
        simp only [Matrix.map_apply, Matrix.smul_apply]; exact cq_smul a (X i j)
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem Phi_apply (E : Matrix (Fin n) κ (Quaternion ℝ)) (X : Matrix κ κ ℂ) :
    Phi E X = E * X.map cq * Eᴴ := rfl

theorem Phi_hermitian (E : Matrix (Fin n) κ (Quaternion ℝ)) {X : Matrix κ κ ℂ}
    (hX : X.IsHermitian) : (Phi E X)ᴴ = Phi E X := by
  rw [Phi_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.conjTranspose_map cq cq_semiconj, hX.eq,
    Matrix.mul_assoc]

theorem Phi_psd (E : Matrix (Fin n) κ (Quaternion ℝ)) [DecidableEq κ] {X : Matrix κ κ ℂ}
    (hX : X.PosSemidef) : QuatPosSemidef (Phi E X) := by
  open scoped MatrixOrder in
  obtain ⟨B, rfl⟩ : ∃ B : Matrix κ κ ℂ, X = Bᴴ * B := by
    refine ⟨CFC.sqrt X, ?_⟩
    have h1 := CFC.sqrt_mul_sqrt_self X hX.nonneg
    have h2 : (CFC.sqrt X)ᴴ = CFC.sqrt X :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
    rw [h2, h1]
  have h : Phi E (Bᴴ * B) = (E * (B.map cq)ᴴ) * (E * (B.map cq)ᴴ)ᴴ := by
    rw [Phi_apply, Matrix.map_mul, Matrix.conjTranspose_map cq cq_semiconj,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h]
  exact quatPosSemidef_gram _

theorem Phi_rankOne (E : Matrix (Fin n) κ (Quaternion ℝ)) (x : κ → ℂ) :
    Phi E (Matrix.vecMulVec x (star x)) =
      Matrix.vecMulVec (E *ᵥ (cq ∘ x)) (star (E *ᵥ (cq ∘ x))) := by
  have h : (Matrix.vecMulVec x (star x)).map cq = Matrix.vecMulVec (cq ∘ x) (star (cq ∘ x)) :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply, Matrix.vecMulVec_apply, Function.comp_apply, Pi.star_apply,
        map_mul, cq_star]
  rw [Phi_apply, h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-! ## The full map and the complex adjoint -/

/-- Columns `δ_a` and `δ_a j`. -/
def Ffull (n : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin n) (Quaternion ℝ) := fun a i =>
  Sum.elim (fun b => if a = b then 1 else 0) (fun b => if a = b then ⟨0, 0, 1, 0⟩ else 0) i

/-- The complex adjoint `χ(Y) = [[Y₁, -Ȳ₂], [Y₂, Ȳ₁]]` for `Y = Y₁ + j Y₂`. -/
def chi (Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Matrix.of fun a b => ⟨(Y a b).re, (Y a b).imI⟩)
    (Matrix.of fun a b => ⟨-(Y a b).imJ, -(Y a b).imK⟩)
    (Matrix.of fun a b => ⟨(Y a b).imJ, -(Y a b).imK⟩)
    (Matrix.of fun a b => ⟨(Y a b).re, -(Y a b).imI⟩)

theorem Ffull_mulVec (u : Fin n ⊕ Fin n → ℂ) (a : Fin n) :
    (Ffull n *ᵥ (cq ∘ u)) a = cq (u (Sum.inl a)) + ⟨0, 0, 1, 0⟩ * cq (u (Sum.inr a)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Ffull, ite_mul]

theorem Phi_Ffull_apply (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) (a b : Fin n) :
    Phi (Ffull n) X a b = cq (X (Sum.inl a) (Sum.inl b)) +
      cq (X (Sum.inl a) (Sum.inr b)) * star ⟨0, 0, 1, 0⟩ +
      ⟨0, 0, 1, 0⟩ * cq (X (Sum.inr a) (Sum.inl b)) +
      ⟨0, 0, 1, 0⟩ * cq (X (Sum.inr a) (Sum.inr b)) * star ⟨0, 0, 1, 0⟩ := by
  simp only [Phi_apply, Matrix.mul_apply, Fintype.sum_sum_type, Ffull, Sum.elim_inl, Sum.elim_inr,
    Matrix.conjTranspose_apply, Matrix.map_apply, apply_ite star, star_one, star_zero, ite_mul,
    mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, add_mul, Finset.sum_add_distrib]
  abel

theorem Phi_Ffull_chi (Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    Phi (Ffull n) (chi Y) = (2 : ℝ) • Y := by
  ext a b <;> simp [Phi_Ffull_apply, chi] <;> ring

theorem chi_hermitian {Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hY : Yᴴ = Y) :
    (chi Y).IsHermitian := by
  have e : ∀ a b, Y a b = star (Y b a) := fun a b => by
    rw [← Matrix.conjTranspose_apply, hY]
  have h0 : ∀ a b, (Y a b).re = (Y b a).re := fun a b => by rw [e a b]; simp
  have h1 : ∀ a b, (Y a b).imI = -(Y b a).imI := fun a b => by rw [e a b]; simp
  have h2 : ∀ a b, (Y a b).imJ = -(Y b a).imJ := fun a b => by rw [e a b]; simp
  have h3 : ∀ a b, (Y a b).imK = -(Y b a).imK := fun a b => by rw [e a b]; simp
  apply Matrix.IsHermitian.ext
  intro i j
  rcases i with a | a <;> rcases j with b | b <;>
    apply Complex.ext <;> simp [chi, h0 a b, h1 a b, h2 a b, h3 a b]

theorem chi_quad_re (Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (u : Fin n ⊕ Fin n → ℂ) :
    (star u ⬝ᵥ (chi Y *ᵥ u)).re =
      (star (Ffull n *ᵥ (cq ∘ u)) ⬝ᵥ (Y *ᵥ (Ffull n *ᵥ (cq ∘ u)))).re := by
  rw [show Ffull n *ᵥ (cq ∘ u) = fun a => cq (u (Sum.inl a)) + ⟨0, 0, 1, 0⟩ * cq (u (Sum.inr a))
    from funext (Ffull_mulVec u)]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.star_apply,
    chi, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  have hre : ∀ (s : Finset (Fin n)) (f : Fin n → Quaternion ℝ), (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
    fun s f => map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f s
  simp only [hre]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem chi_psd {Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hY : QuatPosSemidef Y) :
    (chi Y).PosSemidef := by
  have hH := chi_hermitian hY.1
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun u => ?_⟩
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · rw [chi_quad_re]
    exact hY.2 _
  · exact (hH.im_star_dotProduct_mulVec_self u).symm

/-- Every quaternionic psd matrix is half a sum of rank-one `w w*`. -/
theorem quat_gram {Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hY : QuatPosSemidef Y) :
    ∃ w : (Fin n ⊕ Fin n) → Fin n → Quaternion ℝ,
      (2 : ℝ) • Y = ∑ k, Matrix.vecMulVec (w k) (star (w k)) := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, chi Y = Bᴴ * B := by
    have hX := chi_psd hY
    refine ⟨CFC.sqrt (chi Y), ?_⟩
    have h1 := CFC.sqrt_mul_sqrt_self (chi Y) hX.nonneg
    have h2 : (CFC.sqrt (chi Y))ᴴ = CFC.sqrt (chi Y) :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (chi Y))).isHermitian
    rw [h2, h1]
  have hsum : Bᴴ * B = ∑ k, Matrix.vecMulVec (star (B k)) (star (star (B k))) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
  refine ⟨fun k => Ffull n *ᵥ (cq ∘ star (B k)), ?_⟩
  rw [← Phi_Ffull_chi, hB, hsum, map_sum]
  simp only [Phi_rankOne]

/-! ## Dropping the last `j`-coordinate -/

/-- Columns `δ_a` (`a < n`) and `δ_a j` (`a < n - 1`). -/
def Ered (n : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin (n - 1)) (Quaternion ℝ) := fun a i =>
  Sum.elim (fun b => if a = b then 1 else 0)
    (fun b => if a = Fin.castLE (Nat.sub_le n 1) b then ⟨0, 0, 1, 0⟩ else 0) i

theorem vecMulVec_mul_right (w : Fin n → Quaternion ℝ) (q : Quaternion ℝ) :
    Matrix.vecMulVec (fun a => w a * q) (star fun a => w a * q) =
      Quaternion.normSq q • Matrix.vecMulVec w (star w) := by
  ext a b <;>
    simp [Matrix.vecMulVec_apply, Quaternion.normSq_def'] <;> ring

theorem rankOne_reduce (w : Fin n → Quaternion ℝ) :
    ∃ (x : Fin n ⊕ Fin (n - 1) → ℂ) (c : ℝ), 0 ≤ c ∧
      Matrix.vecMulVec w (star w) = c • Phi (Ered n) (Matrix.vecMulVec x (star x)) := by
  classical
  -- the right multiplier `q`
  obtain ⟨q, hq, hlast⟩ : ∃ q : Quaternion ℝ, q ≠ 0 ∧
      ∀ a : Fin n, (∀ b : Fin (n - 1), a ≠ Fin.castLE (Nat.sub_le n 1) b) →
        (w a * q).imJ = 0 ∧ (w a * q).imK = 0 := by
    by_cases hn : 0 < n
    · let l : Fin n := ⟨n - 1, by omega⟩
      have hl : ∀ a : Fin n, (∀ b : Fin (n - 1), a ≠ Fin.castLE (Nat.sub_le n 1) b) → a = l := by
        intro a ha
        apply Fin.ext
        by_contra hne
        exact ha ⟨a.val, by have := a.isLt; change a.val ≠ n - 1 at hne; omega⟩ (Fin.ext rfl)
      by_cases hw : w l = 0
      · refine ⟨1, one_ne_zero, fun a ha => ?_⟩
        rw [hl a ha, hw]; simp
      · refine ⟨star (w l), star_ne_zero.mpr hw, fun a ha => ?_⟩
        rw [hl a ha, Quaternion.self_mul_star]; simp
    · refine ⟨1, one_ne_zero, fun a _ => absurd a.isLt (by omega)⟩
  set w' : Fin n → Quaternion ℝ := fun a => w a * q
  let x : Fin n ⊕ Fin (n - 1) → ℂ := Sum.elim (fun a => ⟨(w' a).re, (w' a).imI⟩)
    (fun b => ⟨(w' (Fin.castLE (Nat.sub_le n 1) b)).imJ, -(w' (Fin.castLE (Nat.sub_le n 1) b)).imK⟩)
  have hx : Ered n *ᵥ (cq ∘ x) = w' := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Ered, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, x]
    by_cases ha : ∃ b : Fin (n - 1), a = Fin.castLE (Nat.sub_le n 1) b
    · obtain ⟨b0, rfl⟩ := ha
      rw [Finset.sum_eq_single b0]
      · simp only [ite_true]
        ext <;> simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.castLE_injective _ h).symm
      · simp
    · push_neg at ha
      rw [Finset.sum_eq_zero fun b _ => if_neg (ha b)]
      obtain ⟨h2, h3⟩ := hlast a ha
      simp at h2 h3
      ext <;> simp [w'] <;> linarith
  have hnq : 0 < Quaternion.normSq q := lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hq))
  refine ⟨x, (Quaternion.normSq q)⁻¹, inv_nonneg.mpr hnq.le, ?_⟩
  rw [Phi_rankOne, hx, vecMulVec_mul_right, smul_smul, inv_mul_cancel₀ hnq.ne', one_smul]

/-- `Φ` maps the complex psd cone of size `2n - 1` onto the quaternionic psd cone of size `n`. -/
theorem Phi_surj {Y : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hY : QuatPosSemidef Y) :
    ∃ X : Matrix (Fin n ⊕ Fin (n - 1)) (Fin n ⊕ Fin (n - 1)) ℂ, X.PosSemidef ∧ Phi (Ered n) X = Y := by
  classical
  obtain ⟨w, hw⟩ := quat_gram hY
  choose x c hc hxc using fun k => rankOne_reduce (w k)
  refine ⟨∑ k, ((1 / 2 : ℝ) * c k) • Matrix.vecMulVec (x k) (star (x k)), ?_, ?_⟩
  · exact Matrix.posSemidef_sum _ fun k _ =>
      (Matrix.posSemidef_vecMulVec_self_star (x k)).smul (mul_nonneg (by norm_num) (hc k))
  · rw [map_sum]
    simp only [map_smul]
    have hY2 : Y = (1 / 2 : ℝ) • ((2 : ℝ) • Y) := by rw [smul_smul]; norm_num
    rw [hY2, hw, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hxc k, smul_smul]

/-! ## The pulled-back complex lift -/

/-- Real subspace of complex Hermitian matrices. -/
def hermSub (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | X.IsHermitian}
  add_mem' ha hb := Matrix.IsHermitian.add ha hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' a _ h := Matrix.IsHermitian.smul h (IsSelfAdjoint.all a)

/-- `Φ` on `Fin (n + (n - 1))`. -/
def PhiFin (n : ℕ) : Matrix (Fin (n + (n - 1))) (Fin (n + (n - 1))) ℂ →ₗ[ℝ]
    Matrix (Fin n) (Fin n) (Quaternion ℝ) :=
  (Phi (Ered n)).comp
    (Matrix.reindexLinearEquiv ℝ ℂ finSumFinEquiv.symm finSumFinEquiv.symm).toLinearMap

theorem PhiFin_apply (X : Matrix (Fin (n + (n - 1))) (Fin (n + (n - 1))) ℂ) :
    PhiFin n X = Phi (Ered n) (X.submatrix finSumFinEquiv finSumFinEquiv) := rfl

/-- A quaternionic psd lift of size `n` gives a complex psd lift of size `n + (n - 1)`. -/
def complexLiftOfQuat (L : QuatPsdLift n) : ComplexPsdLift (n + (n - 1)) := by
  classical
  let S : Submodule ℝ (Matrix (Fin (n + (n - 1))) (Fin (n + (n - 1))) ℂ) :=
    L.slice.comap (PhiFin n) ⊓ hermSub _
  have hS : ∀ X : S, PhiFin n X.val ∈ L.slice := fun X =>
    Submodule.mem_comap.mp (Submodule.mem_inf.mp X.property).1
  let res : S →ₗ[ℝ] L.slice := ((PhiFin n).comp S.subtype).codRestrict L.slice hS
  exact
  { slice := S
    hermitian := fun X hX => (Submodule.mem_inf.mp hX).2
    projection := L.projection.comp res
    image_psd := by
      ext x
      constructor
      · rintro ⟨X, hX, rfl⟩
        rw [← L.image_psd]
        refine ⟨res X, ?_, rfl⟩
        change QuatPosSemidef (PhiFin n X.val)
        rw [PhiFin_apply]
        exact Phi_psd _ (hX.submatrix _)
      · intro hx
        rw [← L.image_psd] at hx
        obtain ⟨Y, hY, rfl⟩ := hx
        obtain ⟨X0, hX0, hXY⟩ := Phi_surj hY
        let X : Matrix (Fin (n + (n - 1))) (Fin (n + (n - 1))) ℂ :=
          X0.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
        have hXpsd : X.PosSemidef := hX0.submatrix _
        have hPX : PhiFin n X = Y := by
          rw [PhiFin_apply]
          simp only [X, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
            Matrix.submatrix_id_id]
          exact hXY
        have hXS : X ∈ S := Submodule.mem_inf.mpr
          ⟨Submodule.mem_comap.mpr (hPX ▸ Y.property), hXpsd.isHermitian⟩
        refine ⟨⟨X, hXS⟩, hXpsd, ?_⟩
        change L.projection (res ⟨X, hXS⟩) = L.projection Y
        congr 1
        exact Subtype.ext hPX }

/-- Proposition 7.1, quaternionic lower bound, from the complex lower bound. -/
theorem quatLower7_of_lowerBound (h : LowerBoundStatement) :
    ∀ k, Nonempty (QuatPsdLift k) → 7 ≤ k := by
  rintro k ⟨L⟩
  have := h _ ⟨complexLiftOfQuat L⟩
  omega

end FiniteMemory.Twelve.FieldLift
