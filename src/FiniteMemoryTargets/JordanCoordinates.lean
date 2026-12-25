module

public import FiniteMemoryTargets.RecordBridge
public import FiniteMemory.Jordan.NativeSlots
public import JordanIdealTransport

/-! Real orthonormal coordinates preserve the Jordan product, its cone of squares, and the
positive associative form used by the independent statement. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets

open AlbertSequential FiniteMemory.Jordan Matrix
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (b : OrthonormalBasis (Fin N) ℝ E)

omit [FiniteDimensional ℝ E] in
theorem orthonormalCoordinates_dot (x y : E) :
    b.toBasis.equivFun x ⬝ᵥ b.toBasis.equivFun y = ⟪x,y⟫ := by
  change (∑ i, (b.repr x) i * (b.repr y) i) = _
  simp_rw [b.repr_apply_apply]
  simpa only [real_inner_comm x] using b.sum_inner_mul_inner x y

/-- A simple Euclidean Jordan algebra in any chosen orthonormal basis. -/
def jordanCoordinates (J : EuclideanJordanData E) (hs : J.IsSimple)
    (hr : ∃ p : E, p ≠ 0 ∧ p ≠ J.unit ∧ J.product.product p p = p) : JordanSpace N :=
  let e := b.toBasis.equivFun
  let P := J.product.transportProduct e.symm
  { mul := P.product
    e := P.unit
    comm := P.commutative
    identity := P.unit_left
    jordanIdentity := P.jordan_identity
    euclidean := by
      intro x y z
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      change e (J.product.product (e.symm (e x)) (e.symm (e y))) ⬝ᵥ e z =
        e x ⬝ᵥ e (J.product.product (e.symm (e y)) (e.symm (e z)))
      simp only [e.symm_apply_apply, e, orthonormalCoordinates_dot]
      exact J.associative_inner x y z
    simple := by
      have hm (x y : E) : e (J.product.product x y) = P.product (e x) (e y) := by
        change _ = e (J.product.product (e.symm (e x)) (e.symm (e y)))
        rw [e.symm_apply_apply, e.symm_apply_apply]
      have h := P.isSimpleJordan_linearEquiv J.product e hm hs
      intro I hi
      exact h.2 I fun x hx y => (P.commutative x y) ▸ hi x hx y
    rankTwo := by
      obtain ⟨p,h0,h1,hp⟩ := hr
      refine ⟨e p, fun h => h0 (e.map_eq_zero_iff.mp h), fun h => h1 (e.injective h), ?_⟩
      change e (J.product.product (e.symm (e p)) (e.symm (e p))) = e p
      rw [e.symm_apply_apply, hp] }

def albertBasis : OrthonormalBasis (Fin 27) ℝ Glennie.Albert :=
  (stdOrthonormalBasis ℝ Glennie.Albert).reindex (finCongr Glennie.albert_finrank)

def albertJordanSpace : JordanSpace 27 :=
  jordanCoordinates albertBasis Native.data Native.isSimple (by
    let p := Native.standardFrame.atom 0
    have hp := Native.standardFrame.isAtom 0
    refine ⟨p,hp.2.1,?_,hp.1⟩
    intro he
    have h := Native.data.trace_atom hp
    change Native.data.trace p = 1 at h
    rw [he,Native.data.trace_unit,Native.rank_eq_three] at h
    norm_num at h)

theorem albertJordanSpace_isAlbert : isAlbert albertJordanSpace := by
  let e := albertBasis.toBasis.equivFun
  refine ⟨e.symm.trans Native.coordinateEquiv.symm,?_,?_⟩
  · change Native.coordinateEquiv.symm (e.symm (e Native.data.unit)) = unit
    rw [e.symm_apply_apply, ← Native.map_unit, Native.coordinateEquiv.symm_apply_apply]
    rfl
  · intro x y
    apply Native.coordinateEquiv.injective
    rw [jordan_eq,Native.map_product]
    change Native.coordinateEquiv (Native.coordinateEquiv.symm (e.symm
      (e (Native.data.product.product (e.symm x) (e.symm y))))) =
      Native.data.product.product (Native.coordinateEquiv (Native.coordinateEquiv.symm (e.symm x)))
        (Native.coordinateEquiv (Native.coordinateEquiv.symm (e.symm y)))
    simp only [e.symm_apply_apply,Native.coordinateEquiv.apply_symm_apply]

end FiniteMemoryTargets
