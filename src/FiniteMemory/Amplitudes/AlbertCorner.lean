module

public import FiniteMemory.Amplitudes.FrameAttainment
public import FiniteMemory.Corner.BlockOrder

@[expose] public section
noncomputable section

open AlbertSequential FiniteMemory.Amplitudes Module
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FiniteMemory.BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)

theorem no_albert_lieAction {D : QuotientDatum d Glennie.Albert}
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (s : (k : Fin C.blockCount) → Jordan.Native.data.reducedStructureLie →ₗ⁅ℝ⁆
      End ℂ (Fin (C.blockSize k) → ℂ))
    (lift : ∀ (Z : Jordan.Native.data.reducedStructureLie) (x : C.reachable D),
      ∃ y : C.reachable D, (y : C.algebra) =
        congruenceGenerator (Jordan.EuclideanJordanData.Frame.actionMatrix s Z) x ∧
          C.quotient S hF y = Z.val (C.quotient S hF x)) : False :=
  Jordan.Native.no_observable_blockLieLift s (C.reachable D) (C.quotient S hF)
    (C.quotient_surjective S hF) lift C.trace D.u (fun _ h hn => (C.trace_pos_of_ne_zero h hn).ne')
    (C.quotient_trace S hF) (C.start D) (C.start_posDef S hF)

end FiniteMemory.BlockCorner

namespace FiniteMemory.BlockCorner

variable {d : ℕ} {U : MatrixMap d} {hU : IsCP U} {hUU : U * U = U}
    (C : BlockCorner U hU hUU)

theorem no_albert_matrixLieLift {D : QuotientDatum d Glennie.Albert}
    (S : IntertwiningSemigroup D) (hF : U ∈ S.fiber)
    (r : Jordan.Native.data.reducedStructureLie →ₗ⁅ℝ⁆ C.algebra)
    (lift : ∀ (Z : Jordan.Native.data.reducedStructureLie) (x : C.reachable D),
      ∃ y : C.reachable D, (∀ k, y.val k = r Z k * x.val k + x.val k * (r Z k)ᴴ) ∧
          C.quotient S hF y = Z.val (C.quotient S hF x)) : False := by
  let s (k : Fin C.blockCount) :=
    ((Matrix.toLinAlgEquiv' (n := Fin (C.blockSize k)) (R := ℂ)).restrictScalars ℝ).toAlgHom.toLieHom.comp
      (((Pi.evalAlgHom ℝ (fun i => ComplexMatrix (C.blockSize i)) k).toLieHom).comp r)
  apply C.no_albert_lieAction S hF s
  intro Z x
  obtain ⟨y,hy,hq⟩ := lift Z x
  refine ⟨y,funext fun k => ?_,hq⟩
  have hm : (s k Z).toMatrix' = r Z k :=
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _
  change y.val k = (s k Z).toMatrix' * x.val k + x.val k * ((s k Z).toMatrix')ᴴ
  simpa only [hm] using hy k

end FiniteMemory.BlockCorner
