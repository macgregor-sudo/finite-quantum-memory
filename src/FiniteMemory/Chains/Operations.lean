module

public import FiniteMemory.Chains.RectangularCP

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains.RectCPMap

noncomputable def congruence {m n : ℕ} (K : Rect m n) : RectCPMap m n where
  map := (FiniteMemory.matrixCongruence K).toLinearMap
  isCP := (isRectCP_iff_rectAmplifiesPositive _).mpr
    (FiniteMemory.matrixCongruence_amplifiesPositive K)

@[simp] theorem congruence_apply {m n : ℕ} (K : Rect m n) (X : Square n) :
    congruence K X = K * X * Kᴴ := rfl

noncomputable def comp {k m n : ℕ} (T : RectCPMap k m) (U : RectCPMap m n) :
    RectCPMap k n where
  map := T.map.comp U.map
  isCP := (isRectCP_iff_rectAmplifiesPositive _).mpr
    (((isRectCP_iff_rectAmplifiesPositive _).mp T.isCP).comp
      ((isRectCP_iff_rectAmplifiesPositive _).mp U.isCP))

@[simp] theorem comp_apply {k m n : ℕ} (T : RectCPMap k m) (U : RectCPMap m n) (X : Square n) :
    T.comp U X = T (U X) := rfl

noncomputable def add {m n : ℕ} (T U : RectCPMap m n) : RectCPMap m n where
  map := T.map + U.map
  isCP := (isRectCP_iff_rectAmplifiesPositive _).mpr (fun k Y hY =>
    (((isRectCP_iff_rectAmplifiesPositive _).mp T.isCP) k Y hY).add
      (((isRectCP_iff_rectAmplifiesPositive _).mp U.isCP) k Y hY))

@[simp] theorem add_apply {m n : ℕ} (T U : RectCPMap m n) (X : Square n) :
    T.add U X = T X + U X := rfl

noncomputable def measurePrepare {m n : ℕ} (τ : Square m) (hτ : τ.PosSemidef)
    (E : Square n) (hE : E.PosSemidef) : RectCPMap m n :=
  ofKraus (AlbertSequential.positiveMeasurePrepare τ hτ E hE)

@[simp] theorem measurePrepare_apply {m n : ℕ} (τ : Square m) (hτ : τ.PosSemidef)
    (E : Square n) (hE : E.PosSemidef) (X : Square n) :
    measurePrepare τ hτ E hE X = Matrix.trace (E * X) • τ :=
  AlbertSequential.positiveMeasurePrepare_action τ hτ E hE X

end FiniteMemory.Chains.RectCPMap
