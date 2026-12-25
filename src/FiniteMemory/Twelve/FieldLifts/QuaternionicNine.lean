module

public import FiniteMemory.Twelve.FieldLifts.RealSeventeen

/-!
Proposition 7.1, quaternionic upper bound: a quaternionic Hermitian psd lift of the
Albert cone of size `9`, following the construction in the printed proof.

`τ(b) = k b̄ k⁻¹` (an anti-automorphism of `ℍ` fixing `1, i, j`; in coordinates it negates the
`k`-part), `ψ(a,b) = (a, τ b)` (an isometry `𝕆 → ℍ²`). In the Cayley–Dickson convention of the
pinned Albert algebra, `(q,0)(c,d) = (qc, dq)`, so `ψ(qz) = q ψ(z)` for `q ∈ ℝ + ℝi + ℝj`. With
`û = (u₀ + u₁ i + u₂ j, u₃, …, u₇) ∈ ℍ^{1×6}` and `B(z) ∈ ℍ^{6×2}` with rows `ψ(e_r z)`,
`r = 0,3,…,7`, one has `ψ(uz) = û B(z)`. Then
`Λ(a,u,v) = (a, (ū)^, ψ(v̄)) ∈ ℍ^{1×9}` and `Γ(w,z,t) = (ψ(w); B(z); t 1₂) ∈ ℍ^{9×2}` satisfy
`Λ Γ = ψ(a w + ū z + t v̄)`, so the trace pairing of the rank-one elements `xx*`, `x = (a, u, v)`
with `a` real, and `yy*`, `y = (w, z, t)` with `t` real, is
`|Λ Γ|² = Re(Λ Γ Γ* Λ*)`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.FieldLift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Lift
open scoped BigOperators Matrix

/-! ## Quaternionic positive semidefiniteness: closure properties -/

theorem quad_gram_quat {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n (Quaternion ℝ)) (l : m → Quaternion ℝ) :
    l ⬝ᵥ ((G * Gᴴ) *ᵥ star l) = ∑ k, (l ᵥ* G) k * star ((l ᵥ* G) k) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_vecMul]
  rfl

theorem re_quad_gram_quat {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n (Quaternion ℝ)) (l : m → Quaternion ℝ) :
    (l ⬝ᵥ ((G * Gᴴ) *ᵥ star l)).re = ∑ k, Quaternion.normSq ((l ᵥ* G) k) := by
  rw [quad_gram_quat]
  have h := map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (fun k => (l ᵥ* G) k * star ((l ᵥ* G) k))
    Finset.univ
  simp only [QuaternionAlgebra.reₗ_apply] at h
  change (∑ k, (l ᵥ* G) k * star ((l ᵥ* G) k)).re = _ at h
  rw [h]
  simp [Quaternion.self_mul_star]

theorem quatPosSemidef_gram {m : ℕ} {κ : Type*} [Fintype κ] (G : Matrix (Fin m) κ (Quaternion ℝ)) :
    QuatPosSemidef (G * Gᴴ) := by
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], fun v => ?_⟩
  have h := re_quad_gram_quat G (star v)
  rw [star_star] at h
  rw [h]
  exact Finset.sum_nonneg fun k _ => Quaternion.normSq_nonneg

theorem QuatPosSemidef.add {k : ℕ} {X Y : Matrix (Fin k) (Fin k) (Quaternion ℝ)}
    (hX : QuatPosSemidef X) (hY : QuatPosSemidef Y) : QuatPosSemidef (X + Y) := by
  refine ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1], fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Quaternion.re_add]
  exact add_nonneg (hX.2 v) (hY.2 v)

theorem QuatPosSemidef.smul {k : ℕ} {X : Matrix (Fin k) (Fin k) (Quaternion ℝ)}
    (hX : QuatPosSemidef X) {a : ℝ} (ha : 0 ≤ a) : QuatPosSemidef (a • X) := by
  refine ⟨by rw [Matrix.conjTranspose_smul, hX.1, star_trivial], fun v => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul]
  exact mul_nonneg ha (hX.2 v)

theorem QuatPosSemidef.zero (k : ℕ) : QuatPosSemidef (0 : Matrix (Fin k) (Fin k) (Quaternion ℝ)) :=
  ⟨Matrix.conjTranspose_zero, fun v => by simp⟩

theorem QuatPosSemidef.sum {k : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin k) (Fin k) (Quaternion ℝ)) (h : ∀ i ∈ s, QuatPosSemidef (X i)) :
    QuatPosSemidef (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QuatPosSemidef.zero k
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact QuatPosSemidef.add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## The map `ψ` -/

/-- `τ(b) = k b̄ k⁻¹`. -/
def tau (b : Quaternion ℝ) : Quaternion ℝ := ⟨b.re, b.imI, b.imJ, -b.imK⟩

theorem tau_eq (b : Quaternion ℝ) :
    tau b = ⟨0, 0, 0, 1⟩ * star b * (⟨0, 0, 0, 1⟩ : Quaternion ℝ)⁻¹ := by
  have hk : (⟨0, 0, 0, 1⟩ : Quaternion ℝ)⁻¹ = ⟨0, 0, 0, -1⟩ := by
    rw [inv_eq_of_mul_eq_one_right]
    ext <;> simp
  rw [hk]
  ext <;> simp [tau]

/-- `ψ(a,b) = (a, τ b)`. -/
def psi (z : Octonion) : Fin 2 → Quaternion ℝ := ![z.1, tau z.2]

theorem psi_norm (z : Octonion) :
    (∑ l : Fin 2, Quaternion.normSq (psi z l)) = octNormSq z := by
  rw [octNormSq_eq_coords]
  simp [Fin.sum_univ_succ, psi, tau, Quaternion.normSq_def']
  ring

/-- `e_r` for `r = 0, 3, 4, 5, 6, 7`. -/
def basis6 : Fin 6 → Octonion :=
  ![(⟨1, 0, 0, 0⟩, 0), (⟨0, 0, 0, 1⟩, 0),
    (0, ⟨1, 0, 0, 0⟩), (0, ⟨0, 1, 0, 0⟩), (0, ⟨0, 0, 1, 0⟩), (0, ⟨0, 0, 0, 1⟩)]

/-- `û = (u₀ + u₁ i + u₂ j, u₃, …, u₇)`. -/
def hat (u : Octonion) : Fin 6 → Quaternion ℝ :=
  ![⟨u.1.re, u.1.imI, u.1.imJ, 0⟩, (u.1.imK : Quaternion ℝ), (u.2.re : Quaternion ℝ),
    (u.2.imI : Quaternion ℝ), (u.2.imJ : Quaternion ℝ), (u.2.imK : Quaternion ℝ)]

/-- `B(z)`, rows `ψ(e_r z)`. -/
def blockB (z : Octonion) : Matrix (Fin 6) (Fin 2) (Quaternion ℝ) :=
  fun r l => psi (octonionMul (basis6 r) z) l

theorem hat_mul_blockB (u z : Octonion) (l : Fin 2) :
    (∑ r : Fin 6, hat u r * blockB z r l) = psi (octonionMul u z) l := by
  fin_cases l <;> ext <;>
    simp [Fin.sum_univ_succ, hat, blockB, basis6, psi, tau, octonionMul] <;> ring

/-! ## Matrices of the size-9 lift -/

private theorem oct_smul_fst' (r : ℝ) (w : Octonion) : (r • w).1 = r • w.1 := rfl
private theorem oct_smul_snd' (r : ℝ) (w : Octonion) : (r • w).2 = r • w.2 := rfl
private theorem oct_add_fst' (w v : Octonion) : (w + v).1 = w.1 + v.1 := rfl
private theorem oct_add_snd' (w v : Octonion) : (w + v).2 = w.2 + v.2 := rfl

abbrev QIdx := Unit ⊕ (Fin 6 ⊕ Fin 2)

def qidxEquiv : QIdx ≃ Fin 9 := Fintype.equivFinOfCardEq (by simp [QIdx])

def gammaQ0 (r : RowParameters) : Matrix QIdx (Fin 2) (Quaternion ℝ) :=
  Sum.elim (fun _ => psi r.1)
    (Sum.elim (fun i l => blockB r.2.1 i l) (fun i l => if i = l then (r.2.2 : Quaternion ℝ) else 0))

def lambdaQ0 (c : ColumnParameters) : QIdx → Quaternion ℝ :=
  Sum.elim (fun _ => (c.1 : Quaternion ℝ))
    (Sum.elim (hat (octonionConj c.2.1)) (psi (octonionConj c.2.2)))

theorem lambdaQ0_vecMul (c : ColumnParameters) (r : RowParameters) (l : Fin 2) :
    (lambdaQ0 c ᵥ* gammaQ0 r) l =
      psi (c.1 • r.1 + octonionMul (octonionConj c.2.1) r.2.1 + r.2.2 • octonionConj c.2.2) l := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lambdaQ0, gammaQ0,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [hat_mul_blockB]
  rw [Finset.sum_eq_single l]
  · simp only [ite_true]
    generalize octonionMul (octonionConj c.2.1) r.2.1 = m
    generalize octonionConj c.2.2 = v
    fin_cases l <;> ext <;>
      simp [psi, tau, oct_smul_fst', oct_smul_snd', oct_add_fst', oct_add_snd'] <;> ring
  · intro b _ hb
    simp [hb]
  · simp

def gammaQ (r : RowParameters) : Matrix (Fin 9) (Fin 2) (Quaternion ℝ) :=
  (gammaQ0 r).submatrix qidxEquiv.symm id

def lambdaQ (c : ColumnParameters) : Fin 9 → Quaternion ℝ := lambdaQ0 c ∘ qidxEquiv.symm

theorem lambdaQ_vecMul (c : ColumnParameters) (r : RowParameters) :
    lambdaQ c ᵥ* gammaQ r = lambdaQ0 c ᵥ* gammaQ0 r := by
  funext k
  simp only [Matrix.vecMul, dotProduct, lambdaQ, gammaQ, Matrix.submatrix_apply,
    Function.comp_apply, id]
  exact Equiv.sum_comp qidxEquiv.symm (fun i => lambdaQ0 c i * gammaQ0 r i k)

/-- The generators `Γ Γ*`. -/
def genQ (r : RowParameters) : Matrix (Fin 9) (Fin 9) (Quaternion ℝ) := gammaQ r * (gammaQ r)ᴴ

/-- The pairing `X ↦ Re(Λ X Λ*)`. -/
def pairQ : Matrix (Fin 9) (Fin 9) (Quaternion ℝ) →ₗ[ℝ] (ColumnParameters → ℝ) where
  toFun X c := (lambdaQ c ⬝ᵥ (X *ᵥ star (lambdaQ c))).re
  map_add' X Y := by funext c; simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' a X := by funext c; simp [Matrix.smul_mulVec, dotProduct_smul]

theorem pairQ_gen (r : RowParameters) (c : ColumnParameters) :
    pairQ (genQ r) c = tracePairing (colDyad c) (rowDyad r) := by
  change (lambdaQ c ⬝ᵥ ((gammaQ r * (gammaQ r)ᴴ) *ᵥ star (lambdaQ c))).re = _
  rw [re_quad_gram_quat, lambdaQ_vecMul]
  simp only [lambdaQ0_vecMul, psi_norm]
  exact (dyad_pairing_eq_norm c.1 r.2.2 c.2.1 c.2.2 r.1 r.2.1).symm

def sliceQ : Submodule ℝ (Matrix (Fin 9) (Fin 9) (Quaternion ℝ)) :=
  Submodule.span ℝ (Set.range genQ)

theorem sliceQ_hermitian (X : Matrix (Fin 9) (Fin 9) (Quaternion ℝ)) (hX : X ∈ sliceQ) :
    Xᴴ = X := by
  induction hX using Submodule.span_induction with
  | mem _ h =>
      obtain ⟨r, rfl⟩ := h
      exact (quatPosSemidef_gram (gammaQ r)).1
  | zero => exact Matrix.conjTranspose_zero
  | add _ _ _ _ ha hb => rw [Matrix.conjTranspose_add, ha, hb]
  | smul a _ _ h => rw [Matrix.conjTranspose_smul, h, star_trivial]

theorem exists_projQ :
    ∃ proj : sliceQ →ₗ[ℝ] Albert,
      proj '' {X : sliceQ | QuatPosSemidef (X : Matrix (Fin 9) (Fin 9) (Quaternion ℝ))} =
        AlbertCone :=
  exists_projection genQ pairQ pairQ_gen QuatPosSemidef
    (fun w r hw => QuatPosSemidef.sum _ _ fun i _ =>
      QuatPosSemidef.smul (quatPosSemidef_gram (gammaQ (r i))) (hw i))
    (fun X _ hX c => by
      have := hX.2 (star (lambdaQ c))
      rw [star_star] at this
      exact this)

/-- Proposition 7.1, quaternionic upper bound: a quaternionic psd lift of size `9`. -/
theorem quatPsdLift9 : Nonempty (QuatPsdLift 9) :=
  let h := exists_projQ
  ⟨{ slice := sliceQ
     hermitian := sliceQ_hermitian
     projection := h.choose
     image_psd := h.choose_spec }⟩

end FiniteMemory.Twelve.FieldLift
