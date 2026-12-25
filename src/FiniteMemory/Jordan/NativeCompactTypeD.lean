module

public import FiniteMemory.Jordan.CompactOrthogonalComplex
public import FiniteMemory.Jordan.NativeCartanGeometry
public import TauCeti.Algebra.Lie.AdjointAction.CartanConjugacy
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing
public import TauCeti.Algebra.Lie.Subalgebra.Cartan

/-! The complexified compact centralizer has its type-D Cartan. -/

public section
noncomputable section

open LieAlgebra LieAlgebra.Orthogonal Matrix Module TauCeti
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.Jordan

private theorem mem_so_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : Matrix.reindex e e A ∈ so κ ℂ ↔ A ∈ so ι ℂ := by
  rw [mem_so, mem_so]
  constructor
  · intro h
    ext i j
    have he := congrArg (fun B : Matrix κ κ ℂ => B (e i) (e j)) h
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] using he
  · intro h
    ext i j
    exact congrArg (fun B : Matrix ι ι ℂ => B (e.symm i) (e.symm j)) h

private def reindexSo {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) : so ι ℂ ≃ₗ⁅ℂ⁆ so κ ℂ := by
  refine (Matrix.reindexLieEquiv e).ofSubalgebras _ _ ?_
  ext A
  obtain ⟨B, rfl⟩ := (Matrix.reindexLieEquiv e).surjective A
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨B', hB', he⟩
    have he' : B' = B := (Matrix.reindexLieEquiv e).injective he
    exact (mem_so_reindex_iff e B).mpr (he' ▸ hB')
  · intro hB
    exact ⟨B, (mem_so_reindex_iff e B).mp hB, rfl⟩

namespace Native

local notation "𝔤" => data.reducedStructureLie
local notation "𝔪" => frameFixedLie
local notation "D₄" => typeD (Fin 4) ℂ

/-- The compact frame factor complexifies to the split type `D₄` matrix algebra. -/
def frameFixedComplexTypeDEquiv : (ℂ ⊗[ℝ] 𝔪) ≃ₗ⁅ℂ⁆ D₄ := by
  let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
  letI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  exact (complexifyLieEquiv frameFixedOrthogonalEquiv).trans
    ((complexifySoEquiv.trans (reindexSo e)).trans
      ((typeDEquivSo' (Fin 4) ℂ).trans
        (soIndefiniteEquiv (Fin 4) (Fin 4) ℂ Complex.I_mul_I)).symm)

theorem compactCartanPart_commutes (H : LieSubalgebra ℝ 𝔤)
    (hH : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) :
    ∀ D ∈ compactCartanPart H, ∀ A ∈ compactCartanPart H, ⁅D, A⁆ = 0 := by
  intro D hD A hA
  apply Subtype.ext
  apply Subtype.ext
  have h := hH _ ((mem_compactCartanPart H D).mp hD) _ ((mem_compactCartanPart H A).mp hA)
  rw [← LieHom.map_lie] at h
  have hx := congrArg (fun Z : 𝔤 => Z.val) h
  rw [frameFixedInReducedLie_val] at hx
  exact hx

/-- The complexification of the compact Cartan is conjugate to the standard `D₄` Cartan. -/
theorem exists_typeDEquiv_maps_compactCartan (H : LieSubalgebra ℝ 𝔤)
    (hH : (compactCartanPart H).IsCartanSubalgebra) (hComm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) :
    ∃ e : (ℂ ⊗[ℝ] 𝔪) ≃ₗ⁅ℂ⁆ D₄,
      (complexifySubalgebra (compactCartanPart H)).map e.toLieHom = typeDDiagonalCartan ℂ (Fin 4) := by
  let C := complexifySubalgebra (compactCartanPart H)
  let e := frameFixedComplexTypeDEquiv
  let T := C.map e.toLieHom
  let : T.IsCartanSubalgebra := (C.isCartanSubalgebra_map_lieEquiv_iff e).mpr
    (complexifySubalgebra_isCartan _ hH (compactCartanPart_commutes H hComm))
  let : LieAlgebra.IsKilling ℂ D₄ := TypeDStd.isKilling_typeD 4 (by decide)
  let : LieAlgebra ℚ D₄ := LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ D₄
  obtain ⟨g, hg⟩ := T.exists_map_intLieAlgebraLieEquiv_eq (typeDDiagonalCartan ℂ (Fin 4))
  let f := intLieAlgebraLieEquiv g
  refine ⟨e.trans f, ?_⟩
  change C.map (f.toLieHom.comp e.toLieHom) = _
  rw [← hg]
  ext z
  change (∃ x ∈ C, f (e x) = z) ↔ ∃ y ∈ T, f y = z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem finrank_compactCartanPart (H : LieSubalgebra ℝ 𝔤)
    (hH : (compactCartanPart H).IsCartanSubalgebra) (hComm : ∀ X ∈ H, ∀ Y ∈ H, ⁅X, Y⁆ = 0) :
    finrank ℝ (compactCartanPart H) = 4 := by
  obtain ⟨e, he⟩ := exists_typeDEquiv_maps_compactCartan H hH hComm
  rw [← finrank_complexifySubalgebra (compactCartanPart H),
    (e.ofSubalgebras _ _ he).toLinearEquiv.finrank_eq, finrank_typeDDiagonalCartan, Fintype.card_fin]

theorem finrank_native_splitCartan : finrank ℝ standardFrame.splitCartan = 2 :=
  standardFrame.finrank_splitCartan_eq.trans finrank_splitDiagonal_three

theorem finrank_complex_native_splitCartan : finrank ℂ (complexifySubalgebra standardFrame.splitCartan) = 2 :=
  (finrank_complexifySubalgebra _).trans finrank_native_splitCartan

/-- The complexification has a rank-six Cartan containing every split element `H_a`. -/
theorem exists_complexCartan_of_rank_six_containing_split :
    ∃ H : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤), H.IsCartanSubalgebra ∧ finrank ℂ H = 6 ∧
      complexifySubalgebra standardFrame.splitCartan ≤ H := by
  obtain ⟨H, hH, hT, hs, hc⟩ := exists_cartan_with_compactCartan
  refine ⟨complexifySubalgebra H, complexifySubalgebra_isCartan H hH hc, ?_, ?_⟩
  · rw [finrank_complexifySubalgebra, finrank_cartan_eq_add H hs hc,
      finrank_compactCartanPart H hT hc, finrank_native_splitCartan]
  · intro _ h
    exact ⟨hs h.1, hs h.2⟩

/-- The inclusion of the two-dimensional split plane, the span of the `H_a`, into any containing
complex Cartan. -/
def complexCartanSplitInclusion (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤))
    (hH : complexifySubalgebra standardFrame.splitCartan ≤ H) (a : SplitDiagonal 3) : H :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] standardFrame.diagonalLieMap a, hH (tmul_mem_complexifySubalgebra _ 1 ⟨a, rfl⟩)⟩

theorem complexCartanSplitInclusion_val (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤))
    (hH : complexifySubalgebra standardFrame.splitCartan ≤ H) (a : SplitDiagonal 3) :
    (complexCartanSplitInclusion H hH a).val = (1 : ℂ) ⊗ₜ[ℝ] standardFrame.diagonalLieMap a := by
  unfold complexCartanSplitInclusion
  rfl

end Native
end FiniteMemory.Jordan
