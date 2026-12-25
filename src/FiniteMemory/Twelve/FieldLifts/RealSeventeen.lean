module

public import FiniteMemory.Twelve.Defs

/-!
Proposition 7.1, real upper bound: a real symmetric psd lift of the Albert cone of size
`17`.

The construction follows `FiniteMemory/Lift/WholeCone.lean`; the printed proof cites Yin's slice.
For an atom `p = xx*` with `x = (a, u, v)` (`a` real) and an atom `q = yy*` with
`y = (w, z, t)` (`t` real), the trace pairing is `|a w + ū z + t v̄|²`
(`FiniteMemory.Lift.dyad_pairing_eq_norm`). Put
`Λ(a,u,v) = (a | coords ū | coords v̄) ∈ ℝ^{1×17}` and
`Γ(w,z,t) = (coords w ; (coords (e_r z))_{r<8} ; t I₈) ∈ ℝ^{17×8}`,
so `Λ Γ = coords (a w + ū z + t v̄)` and `⟨xx*, yy*⟩ = Λ Γ Γᵀ Λᵀ`. The slice is the real span of
the `Γ Γᵀ`, and the projection is read off from the pairings with the elements `xx*`.

The first section is a generic construction, reused by the quaternionic size-nine lift.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.FieldLift

open AlbertSequential AlbertSequential.NativeAnalysis FiniteMemory.Lift
open scoped BigOperators Matrix

/-! ## Generic kit -/

/-- Restated here because `positive_of_atom_pairing` in `FiniteMemory/Lift/WholeCone.lean` is
private. -/
theorem positive_of_atom_pairing (x : Albert)
    (h : ∀ p : Albert, IsAtom p → 0 ≤ tracePairing p x) : IsPositive x := by
  apply (isPositive_iff_dual_squares x).mpr
  intro y
  obtain ⟨p,w,hp,hw,hy⟩ := positive_sum_atoms (jordanMul y y) (isPositive_square y)
  rw [hy]
  change 0 ≤ nativePairingFunctional x (∑ i, w i • p i)
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul]
  change 0 ≤ w i * tracePairing x (p i)
  rw [tracePairing_comm]
  exact mul_nonneg (hw i) (h _ (hp i))

/-- Generic construction: generators indexed by the vectors `y = (w, z, t)` with `t` real, a
real-linear pairing with the vectors `x = (a, u, v)`, `a` real, that reproduces the trace pairing of
`xx*` and `yy*`, and a cone predicate `P` containing nonnegative
combinations of generators and pairing nonnegatively, give a projection of the span of the
generators whose image of `P` is the Albert cone. -/
theorem exists_projection {M : Type*} [AddCommGroup M] [Module ℝ M]
    (gen : RowParameters → M) (pair : M →ₗ[ℝ] (ColumnParameters → ℝ))
    (hpair : ∀ r c, pair (gen r) c = tracePairing (colDyad c) (rowDyad r))
    (P : M → Prop)
    (hPsum : ∀ (w : Fin 3 → ℝ) (r : Fin 3 → RowParameters), (∀ i, 0 ≤ w i) →
      P (∑ i, w i • gen (r i)))
    (hPpair : ∀ X ∈ Submodule.span ℝ (Set.range gen), P X → ∀ c, 0 ≤ pair X c) :
    ∃ proj : Submodule.span ℝ (Set.range gen) →ₗ[ℝ] Albert,
      proj '' {X | P (X : M)} = AlbertCone := by
  set V := Submodule.span ℝ (Set.range gen)
  have hrange : ∀ X : V, pair X.val ∈ LinearMap.range pairAlbert := by
    have h : V ≤ (LinearMap.range pairAlbert).comap pair := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      refine ⟨rowDyad r, ?_⟩
      funext c
      exact (hpair r c).symm
    exact fun X => h X.property
  let proj : V →ₗ[ℝ] Albert :=
    (LinearEquiv.ofInjective pairAlbert pairAlbert_injective).symm.toLinearMap.comp
      ((pair.comp V.subtype).codRestrict _ hrange)
  have hproj : ∀ X : V, pairAlbert (proj X) = pair X.val := fun X =>
    congrArg Subtype.val ((LinearEquiv.ofInjective pairAlbert pairAlbert_injective).apply_symm_apply
      ⟨pair X.val, hrange X⟩)
  have hgen : ∀ r, proj ⟨gen r, Submodule.subset_span (Set.mem_range_self r)⟩ = rowDyad r := by
    intro r
    apply pairAlbert_injective
    rw [hproj]
    funext c
    exact hpair r c
  refine ⟨proj, ?_⟩
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    apply positive_of_atom_pairing
    intro p hp
    obtain ⟨a, u, v, rfl⟩ := atom_left_real_pivot p hp
    have h := congrFun (hproj X) (a, u, v)
    change tracePairing (colDyad (a, u, v)) (proj X) = _ at h
    change 0 ≤ tracePairing (colDyad (a, u, v)) (proj X)
    rw [h]
    exact hPpair X.val X.property hX _
  · intro hx
    obtain ⟨p, w, hp, hw, hxsum⟩ := positive_sum_atoms x hx
    have hrow (i : Fin 3) : ∃ r : RowParameters, p i = rowDyad r := by
      obtain ⟨a, b, c, h⟩ := atom_right_real_pivot (p i) (hp i)
      exact ⟨(a, b, c), h⟩
    choose r hr using hrow
    let X (i : Fin 3) : V := ⟨gen (r i), Submodule.subset_span (Set.mem_range_self _)⟩
    refine ⟨∑ i, w i • X i, ?_, ?_⟩
    · change P ((∑ i : Fin 3, w i • X i : V) : M)
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact hPsum w r hw
    · rw [map_sum, hxsum]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hr i, ← hgen (r i)]

/-! ## Real coordinates of octonions -/

/-- The eight real coordinates. -/
def coord8 (w : Octonion) : Fin 8 → ℝ :=
  ![w.1.re, w.1.imI, w.1.imJ, w.1.imK, w.2.re, w.2.imI, w.2.imJ, w.2.imK]

/-- The standard real basis, dual to `coord8`. -/
def basis8 : Fin 8 → Octonion :=
  ![(⟨1, 0, 0, 0⟩, 0), (⟨0, 1, 0, 0⟩, 0), (⟨0, 0, 1, 0⟩, 0), (⟨0, 0, 0, 1⟩, 0),
    (0, ⟨1, 0, 0, 0⟩), (0, ⟨0, 1, 0, 0⟩), (0, ⟨0, 0, 1, 0⟩), (0, ⟨0, 0, 0, 1⟩)]

/-- `L_z` in coordinates: row `r` is `coord8 (e_r z)`. -/
def blockL (z : Octonion) : Matrix (Fin 8) (Fin 8) ℝ := fun r k => coord8 (octonionMul (basis8 r) z) k

theorem coord8_mul (u z : Octonion) (k : Fin 8) :
    (∑ r : Fin 8, coord8 u r * blockL z r k) = coord8 (octonionMul u z) k := by
  fin_cases k <;>
    simp [Fin.sum_univ_succ, coord8, blockL, basis8, octonionMul] <;> ring

theorem coord8_norm (w : Octonion) : (∑ k : Fin 8, coord8 w k ^ 2) = octNormSq w := by
  rw [octNormSq_eq_coords]
  simp [Fin.sum_univ_succ, coord8]
  ring

/-! ## Matrices of the size-17 lift -/

abbrev RIdx := Unit ⊕ (Fin 8 ⊕ Fin 8)

def ridxEquiv : RIdx ≃ Fin 17 := Fintype.equivFinOfCardEq (by simp [RIdx])

/-- `Γ(w,z,t)` on the structured index. -/
def gammaR0 (r : RowParameters) : Matrix RIdx (Fin 8) ℝ :=
  Sum.elim (fun _ => coord8 r.1)
    (Sum.elim (fun i k => blockL r.2.1 i k) (fun i k => if i = k then r.2.2 else 0))

/-- `Λ(a,u,v)` on the structured index. -/
def lambdaR0 (c : ColumnParameters) : RIdx → ℝ :=
  Sum.elim (fun _ => c.1) (Sum.elim (coord8 (octonionConj c.2.1)) (coord8 (octonionConj c.2.2)))

theorem lambdaR0_vecMul (c : ColumnParameters) (r : RowParameters) (k : Fin 8) :
    (lambdaR0 c ᵥ* gammaR0 r) k =
      coord8 (c.1 • r.1 + octonionMul (octonionConj c.2.1) r.2.1 + r.2.2 • octonionConj c.2.2) k := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, lambdaR0, gammaR0,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, coord8_mul]
  rw [Finset.sum_eq_single k]
  · have hadd : ∀ (x y : Octonion) (k : Fin 8), coord8 (x + y) k = coord8 x k + coord8 y k := by
      intro x y k; fin_cases k <;> rfl
    have hsmul : ∀ (s : ℝ) (x : Octonion) (k : Fin 8), coord8 (s • x) k = s * coord8 x k := by
      intro s x k; fin_cases k <;> rfl
    simp only [ite_true, hadd, hsmul]
    ring
  · intro b _ hb
    simp [hb]
  · simp

def gammaR (r : RowParameters) : Matrix (Fin 17) (Fin 8) ℝ := (gammaR0 r).submatrix ridxEquiv.symm id

def lambdaR (c : ColumnParameters) : Fin 17 → ℝ := lambdaR0 c ∘ ridxEquiv.symm

theorem lambdaR_vecMul (c : ColumnParameters) (r : RowParameters) :
    lambdaR c ᵥ* gammaR r = lambdaR0 c ᵥ* gammaR0 r := by
  funext k
  simp only [Matrix.vecMul, dotProduct, lambdaR, gammaR, Matrix.submatrix_apply, Function.comp_apply,
    id]
  exact Equiv.sum_comp ridxEquiv.symm (fun i => lambdaR0 c i * gammaR0 r i k)

/-- The generators `Γ Γᵀ`. -/
def genR (r : RowParameters) : Matrix (Fin 17) (Fin 17) ℝ := gammaR r * (gammaR r)ᵀ

/-- The pairing `X ↦ Λ X Λᵀ`. -/
def pairR : Matrix (Fin 17) (Fin 17) ℝ →ₗ[ℝ] (ColumnParameters → ℝ) where
  toFun X c := lambdaR c ⬝ᵥ (X *ᵥ lambdaR c)
  map_add' X Y := by funext c; simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' a X := by funext c; simp [Matrix.smul_mulVec, dotProduct_smul]

theorem quad_gram_real {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) (l : m → ℝ) :
    l ⬝ᵥ ((G * Gᵀ) *ᵥ l) = ∑ k, (l ᵥ* G) k ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose]
  simp [dotProduct, sq]

theorem pairR_gen (r : RowParameters) (c : ColumnParameters) :
    pairR (genR r) c = tracePairing (colDyad c) (rowDyad r) := by
  change lambdaR c ⬝ᵥ ((gammaR r * (gammaR r)ᵀ) *ᵥ lambdaR c) = _
  rw [quad_gram_real, lambdaR_vecMul]
  simp only [lambdaR0_vecMul, coord8_norm]
  exact (dyad_pairing_eq_norm c.1 r.2.2 c.2.1 c.2.2 r.1 r.2.1).symm

theorem genR_psd (r : RowParameters) : (genR r).PosSemidef := by
  have := Matrix.posSemidef_self_mul_conjTranspose (gammaR r)
  simpa [genR, Matrix.conjTranspose_eq_transpose_of_trivial] using this

def sliceR : Submodule ℝ (Matrix (Fin 17) (Fin 17) ℝ) := Submodule.span ℝ (Set.range genR)

theorem sliceR_symm (X : Matrix (Fin 17) (Fin 17) ℝ) (hX : X ∈ sliceR) : X.IsSymm := by
  induction hX using Submodule.span_induction with
  | mem _ h =>
      obtain ⟨r, rfl⟩ := h
      exact Matrix.IsSymm.ext fun i j => by
        simp [genR, Matrix.mul_apply, mul_comm]
  | zero => exact Matrix.isSymm_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ h => exact h.smul a

theorem exists_projR :
    ∃ proj : sliceR →ₗ[ℝ] Albert,
      proj '' {X : sliceR | (X : Matrix (Fin 17) (Fin 17) ℝ).PosSemidef} = AlbertCone :=
  exists_projection genR pairR pairR_gen (fun X => X.PosSemidef)
    (fun w r hw => Matrix.posSemidef_sum _ fun i _ => (genR_psd (r i)).smul (hw i))
    (fun X _ hX c => by
      have := hX.dotProduct_mulVec_nonneg (lambdaR c)
      change 0 ≤ lambdaR c ⬝ᵥ (X *ᵥ lambdaR c)
      simpa [star_trivial] using this)

/-- Proposition 7.1, real upper bound: a real psd lift of size `17`. -/
theorem realPsdLift17 : Nonempty (RealPsdLift 17) :=
  let h := exists_projR
  ⟨{ slice := sliceR
     symmetric := sliceR_symm
     projection := h.choose
     image_psd := h.choose_spec }⟩

end FiniteMemory.Twelve.FieldLift
