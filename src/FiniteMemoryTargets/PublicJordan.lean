module

public import FiniteMemoryTargets.JordanCoordinates
public import FiniteMemory.Jordan.Speciality

/-! The coordinate algebra of the statement interface, on Euclidean space with the standard inner
product. -/

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open AlbertSequential FiniteMemory.Jordan Module Matrix
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

abbrev PublicHilbert (N : ℕ) := EuclideanSpace ℝ (Fin N)
def publicBasis (N : ℕ) : Basis (Fin N) ℝ (PublicHilbert N) := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
variable {N : ℕ} (Q : JordanSpace N)

def publicProduct : UnitalJordanProduct (Space N) where
  product := Q.mul
  unit := Q.e
  commutative := Q.comm
  unit_left := Q.identity
  jordan_identity := Q.jordanIdentity

def publicData : EuclideanJordanData (PublicHilbert N) where
  product := (publicProduct Q).transportProduct (publicBasis N).equivFun
  associative_inner x y z := by
    rw [← orthonormalCoordinates_dot (EuclideanSpace.basisFun (Fin N) ℝ),
      ← orthonormalCoordinates_dot (EuclideanSpace.basisFun (Fin N) ℝ) x]
    let c := (publicBasis N).equivFun
    change c (c.symm (Q.mul (c x) (c y))) ⬝ᵥ c z = c x ⬝ᵥ c (c.symm (Q.mul (c y) (c z)))
    rw [c.apply_symm_apply,c.apply_symm_apply]
    exact Q.euclidean _ _ _

theorem publicData_product (x y : PublicHilbert N) :
    (publicBasis N).equivFun ((publicData Q).product.product x y) =
      Q.mul ((publicBasis N).equivFun x) ((publicBasis N).equivFun y) :=
  (publicProduct Q).transportProduct_apply _ _ _

theorem publicData_unit : (publicBasis N).equivFun (publicData Q).unit = Q.e :=
  (publicProduct Q).transportProduct_unit _

theorem publicData_unit_ne_zero : Q.e ≠ 0 := by
  obtain ⟨p,hp,_,_⟩ := Q.rankTwo
  intro h
  apply hp
  rw [← Q.identity p,h,Q.mul.map_zero,LinearMap.zero_apply]

theorem publicData_simple : (publicData Q).IsSimple := by
  let e := (publicBasis N).equivFun
  have h : (publicProduct Q).IsSimpleJordan :=
    ⟨publicData_unit_ne_zero Q,fun I hi => Q.simple I (fun x hx y => Q.comm y x ▸ hi x hx y)⟩
  apply (publicData Q).product.isSimpleJordan_linearEquiv (publicProduct Q) e.symm _ h
  intro x y
  apply e.injective
  rw [e.apply_symm_apply,publicData_product]
  change Q.mul x y = Q.mul (e (e.symm x)) (e (e.symm y))
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem publicData_square (x : PublicHilbert N) :
    (publicBasis N).equivFun x ∈ squares Q ↔ x ∈ (publicData Q).cone := by
  let c := (publicBasis N).equivFun
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨c.symm y,c.injective ?_⟩
    rw [publicData_product]
    change c x = Q.mul (c (c.symm y)) (c (c.symm y))
    simpa only [c.apply_symm_apply] using hy.symm
  · rintro ⟨y,rfl⟩
    exact ⟨c y,(publicData_product Q y y).symm⟩

theorem rank_ge_two_of_proper_idempotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (J : EuclideanJordanData E)
    (he : J.unit ≠ 0) {p : E} (h0 : p ≠ 0) (h1 : p ≠ J.unit) (hp : J.IsIdempotent p) :
    2 ≤ J.rank := by
  obtain ⟨n,⟨F⟩⟩ := J.exists_frame
  rw [← J.frame_size_eq_rank F]
  by_contra! hn
  interval_cases n
  · exact he (by simpa using F.sum_eq_unit.symm)
  · have hunit : F.atom 0 = J.unit := by simpa using F.sum_eq_unit
    have hprim : J.IsAtom J.unit := hunit ▸ F.isAtom 0
    have hr (x : E) : J.product.product x J.unit = x :=
      (J.product.commutative _ _).trans (J.product.unit_left x)
    have hz : J.product.product p (J.unit - p) = 0 := by rw [map_sub,hr,hp,sub_self]
    have hq : J.product.product (J.unit-p) (J.unit-p) = J.unit - p := by
      rw [J.product.product.map_sub, LinearMap.sub_apply,J.product.unit_left,hz,sub_zero]
    rcases hprim.2.2 p (J.unit-p) hp hq hz (by abel) with h | h
    · exact h0 h
    · exact h1 (sub_eq_zero.mp h).symm

theorem publicData_rank : 2 ≤ (publicData Q).rank := by
  let e := (publicBasis N).equivFun
  obtain ⟨p,h0,h1,hp⟩ := Q.rankTwo
  apply rank_ge_two_of_proper_idempotent (publicData Q) (publicData_simple Q).1
    (p := e.symm p) (fun he => h0 (e.symm.map_eq_zero_iff.mp he))
  · intro he
    apply h1
    rw [← publicData_unit Q,← he,e.apply_symm_apply]
  · apply e.injective
    rw [publicData_product]
    change Q.mul (e (e.symm p)) (e (e.symm p)) = e (e.symm p)
    simpa only [e.apply_symm_apply] using hp

theorem publicData_isAlbert : (publicData Q).IsAlbert ↔ isAlbert Q := by
  let e := (publicBasis N).equivFun
  constructor
  · rintro ⟨f,hf,hm⟩
    refine ⟨e.symm.trans f,?_,?_⟩
    · change f (e.symm Q.e) = _
      rw [← publicData_unit Q,e.symm_apply_apply]
      exact hf
    · intro x y
      rw [jordan_eq]
      change f (e.symm (Q.mul x y)) = jordanMul (f (e.symm x)) (f (e.symm y))
      rw [← hm]
      congr 1
  · rintro ⟨f,hf,hm⟩
    refine ⟨e.trans f,?_,?_⟩
    · exact (congrArg f (publicData_unit Q)).trans hf
    · intro x y
      exact (congrArg f (publicData_product Q x y)).trans
        ((hm (e x) (e y)).trans (jordan_eq _ _))

end FiniteMemoryTargets
