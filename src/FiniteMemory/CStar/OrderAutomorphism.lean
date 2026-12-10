module

public import FiniteMemory.Corner.Support
public import FiniteMemory.Corner.BlockOrder
public import FiniteMemory.Chains.RectangularCP

@[expose] public section
noncomputable section
namespace FiniteMemory
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem proportional_of_outer_le {I : Type*} [Fintype I] (u v : I → ℂ) (a : I)
    (ha : u a = 1) (h : (vecMulVec u (star u) - vecMulVec v (star v)).PosSemidef) :
    v = v a • u := by
  classical
  by_cases h0 : v = 0
  · simp [h0]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h0
  have hk (z : I → ℂ) (hz : star u ⬝ᵥ z = 0) : star v ⬝ᵥ z = 0 := by
    have hker : vecMulVec u (star u) *ᵥ z = 0 := by rw [vecMulVec_mulVec, hz]; simp
    have hval := congrFun (mulVec_eq_zero_of_pos_bound (posSemidef_vecMulVec_self_star v) h hker) j
    rw [vecMulVec_mulVec] at hval
    change v j * (star v ⬝ᵥ z) = 0 at hval
    exact (mul_eq_zero.mp hval).resolve_left hj
  funext i
  let z : I → ℂ := Pi.single i (1 : ℂ) - Pi.single a (star (u i))
  have hzero : star u ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, ha]
  have hi := hk z hzero
  simp only [z, dotProduct_sub, dotProduct_single, Pi.star_apply, mul_one, sub_eq_zero] at hi
  simpa using congrArg star hi

/-- Every Kraus operator of the identity is scalar. The Choi matrix of the identity has rank one. -/
theorem scalar_kraus_of_congruence_sum_id {d : ℕ} [NeZero d] {I : Type*} [Fintype I]
    (K : I → ComplexMatrix d) (h : ∀ X : ComplexMatrix d, ∑ i, K i * X * (K i)ᴴ = X)
    (i : I) : ∃ c : ℂ, K i = c • 1 := by
  classical
  open AlbertSequential in
  have hc : (∑ j, rankOneChoi (K j)) = rankOneChoi 1 := by
    apply choiAction_injective
    intro X
    let f : ChoiMatrix d →+ ComplexMatrix d :=
      { toFun := fun C => choiAction C X, map_zero' := choiAction_zero X,
        map_add' := fun C D => choiAction_add C D X }
    change f (∑ j, rankOneChoi (K j)) = choiAction (rankOneChoi 1) X
    rw [map_sum]
    simpa only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rankOneChoi_action,
      Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using h X
  have hle : AlbertSequential.rankOneChoi (K i) ≤ AlbertSequential.rankOneChoi 1 := by
    rw [← hc]
    exact Finset.single_le_sum (fun t _ => (AlbertSequential.rankOneChoi_positive (K t)).nonneg)
      (Finset.mem_univ i)
  let e (a : Fin d × Fin d) := (1 : ComplexMatrix d) a.2 a.1
  let v (a : Fin d × Fin d) := K i a.2 a.1
  have hv := proportional_of_outer_le e v (0,0) (by simp [e]) (Matrix.le_iff.mp hle)
  exact ⟨v (0,0), Matrix.ext fun a b => congrFun hv (b,a)⟩

namespace IsBlockCP

variable {r : ℕ} {n : Fin r → ℕ}
abbrev Blocks (n : Fin r → ℕ) := ∀ k, ComplexMatrix (n k)
def entry (F : Blocks n →ₗ[ℂ] Blocks n) (j i : Fin r) :
    ComplexMatrix (n i) →ₗ[ℂ] ComplexMatrix (n j) :=
  (LinearMap.proj j).comp (F.comp (LinearMap.single ℂ _ i))

theorem entry_cp {F : Blocks n →ₗ[ℂ] Blocks n} (hF : IsBlockCP F) (j i : Fin r) :
    Chains.IsRectCP (entry F j i) := by
  apply (Chains.isRectCP_iff_rectAmplifiesPositive _).mpr
  intro k Y hY
  let W (a b : Fin k) : ComplexMatrix (n i) := fun c d => Y (a,c) (b,d)
  let B : Matrix (Fin k) (Fin k) (Blocks n) :=
    fun a b => Pi.single i (W a b)
  have hp (t : Fin r) : (blockMatrix B t).PosSemidef := by
    by_cases hi : i = t
    · subst t
      convert hY using 1
      ext ⟨a,c⟩ ⟨b,d⟩
      exact congrArg (fun M : ComplexMatrix (n i) => M c d)
        (show (Pi.single i (W a b) : Blocks n) i = W a b from Pi.single_eq_same ..)
    · have hz : blockMatrix B t = 0 := by
        ext ⟨a,c⟩ ⟨b,d⟩
        exact congrArg (fun M : ComplexMatrix (n t) => M c d)
          (show (Pi.single i (W a b) : Blocks n) t = 0 from Pi.single_eq_of_ne (Ne.symm hi) _)
      rw [hz]
      exact Matrix.PosSemidef.zero
  exact hF k B hp j

theorem entry_kraus {F : Blocks n →ₗ[ℂ] Blocks n} (hF : IsBlockCP F) (j i : Fin r) :
    ∃ (b : ℕ) (K : Fin b → Chains.Rect (n j) (n i)),
      ∀ X, F (Pi.single i X) j = ∑ t, K t * X * (K t)ᴴ := by
  obtain ⟨L,hL⟩ := entry_cp hF j i
  refine ⟨L.length,L.get,fun X => (hL X).trans ?_⟩
  conv_lhs => rw [← List.ofFn_get L]
  exact Chains.rectKrausAction_ofFn _ _

theorem zero_kraus_of_congruence_sum_zero {m d : ℕ} {I : Type*} [Fintype I]
    (K : I → Chains.Rect m d) (h : ∑ i, K i * (K i)ᴴ = 0) (i : I) : K i = 0 := by
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  have hsum := Finset.single_le_sum (fun t (_ : t ∈ (Finset.univ : Finset I)) =>
    (Matrix.posSemidef_self_mul_conjTranspose (K t)).nonneg) (Finset.mem_univ i)
  rw [h] at hsum
  exact le_antisymm hsum (Matrix.posSemidef_self_mul_conjTranspose (K i)).nonneg

/-- In a CP partition of the identity, each off-diagonal block map vanishes. -/
theorem off_diagonal_eq_zero {I : Type*} [Fintype I] (F : I → Blocks n →ₗ[ℂ] Blocks n)
    (hF : ∀ l, IsBlockCP (F l)) (hsum : ∀ X, ∑ l, F l X = X)
    {j i : Fin r} (hij : i ≠ j) (l : I) (X : ComplexMatrix (n i)) : F l (Pi.single i X) j = 0 := by
  classical
  choose b K hK using fun l => entry_kraus (hF l) j i
  let A (t : Σ l, Fin (b l)) := K t.1 t.2
  have h0 := congrFun (hsum (Pi.single i 1)) j
  rw [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hij)] at h0
  simp only [hK, Matrix.mul_one] at h0
  have hzero : ∑ t, A t * (A t)ᴴ = 0 := by rwa [Fintype.sum_sigma]
  rw [hK]
  exact Finset.sum_eq_zero fun t _ => by
    rw [show K l t = 0 from zero_kraus_of_congruence_sum_zero A hzero ⟨l,t⟩]
    simp

private theorem diagonal_scalar {I : Type*} [Fintype I] (F : I → Blocks n →ₗ[ℂ] Blocks n)
    (hF : ∀ l, IsBlockCP (F l)) (hsum : ∀ X, ∑ l, F l X = X)
    (i : Fin r) [NeZero (n i)] (l : I) :
    ∃ c : ℂ, ∀ X : ComplexMatrix (n i), F l (Pi.single i X) i = c • X := by
  classical
  choose b K hK using fun l => entry_kraus (hF l) i i
  let A (t : Σ l, Fin (b l)) := K t.1 t.2
  have hid (X : ComplexMatrix (n i)) : ∑ t, A t * X * (A t)ᴴ = X := by
    have he := congrFun (hsum (Pi.single i X)) i
    rw [Finset.sum_apply, Pi.single_eq_same] at he
    simpa only [Fintype.sum_sigma, A, ← hK] using he
  choose c hc using scalar_kraus_of_congruence_sum_id A hid
  refine ⟨∑ t, c ⟨l,t⟩ * star (c ⟨l,t⟩), fun X => ?_⟩
  rw [hK, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [show K l t = _ from hc ⟨l,t⟩]
  simp [Matrix.conjTranspose_smul, smul_smul, mul_comm]

/-- A summand of the identity acts on each full matrix block by a scalar. -/
theorem scalar_on_blocks_of_sum_id {I : Type*} [Fintype I] (F : I → Blocks n →ₗ[ℂ] Blocks n)
    (hF : ∀ l, IsBlockCP (F l)) (hsum : ∀ X, ∑ l, F l X = X)
    (j : Fin r) [NeZero (n j)] (l : I) : ∃ c : ℂ, ∀ X, F l X j = c • X j := by
  classical
  obtain ⟨c,hc⟩ := diagonal_scalar F hF hsum j l
  refine ⟨c, fun X => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single X, map_sum, Finset.sum_apply]
  exact (Finset.sum_eq_single j (fun i _ hi => off_diagonal_eq_zero F hF hsum hi l (X i))
    (fun hj => (hj (Finset.mem_univ _)).elim)).trans (hc (X j))

end IsBlockCP

private theorem isUnit_complex_smul {d : ℕ} {c : ℂ} (hc : c ≠ 0) {X : ComplexMatrix d}
    (hX : IsUnit X) : IsUnit (c • X) := by
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ _)).mul hX

/-- A matrix CP map with a CP left inverse on the same finite matrix algebra is an
invertible congruence. No trace or unit normalization is needed. -/
theorem congruence_of_cp_leftInverse {d : ℕ} [NeZero d] (F G : MatrixMap d)
    (hF : IsCP F) (hG : IsCP G) (h : ∀ X, G (F X) = X) :
    ∃ a : (ComplexMatrix d)ˣ, ∀ X, F X = (a : ComplexMatrix d) * X * (a : ComplexMatrix d)ᴴ := by
  classical
  obtain ⟨p,K,hK⟩ := hF.exists_kraus_fin
  obtain ⟨q,L,hL⟩ := hG.exists_kraus_fin
  let A (z : Fin q × Fin p) := L z.1 * K z.2
  have hA (X : ComplexMatrix d) : ∑ z, A z * X * (A z)ᴴ = X := by
    conv_rhs => rw [← h X, hL, hK]
    simp only [A, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  choose c hc using scalar_kraus_of_congruence_sum_id A hA
  obtain ⟨z,hz⟩ : ∃ z, c z ≠ 0 := by
    by_contra! h0
    have h1 := hA 1
    simp [hc, h0] at h1
  have hinv : IsUnit (A z) := by rw [hc z]; exact isUnit_complex_smul hz isUnit_one
  change IsUnit (L z.1 * K z.2) at hinv
  obtain ⟨a,ha⟩ := isUnit_of_mul_isUnit_left hinv
  let b := (↑a⁻¹ : ComplexMatrix d)
  have hk (i : Fin p) : K i = c (z.1,i) • b := by
    calc
      K i = b * ((a : ComplexMatrix d) * K i) := by simp [b, ← mul_assoc]
      _ = b * A (z.1,i) := by rw [ha]
      _ = c (z.1,i) • b := by rw [hc]; simp
  let s := ∑ i, ‖c (z.1,i)‖ ^ 2
  have hs : 0 < s := by
    apply lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hz))
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖c (z.1,i)‖) (Finset.mem_univ z.2)
  have hsc : (s : ℂ) = ∑ i, c (z.1,i) * star (c (z.1,i)) := by
    simp [s, Complex.sq_norm, Complex.mul_conj]
  let t : ℂ := Real.sqrt s
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  obtain ⟨a',ha'⟩ := isUnit_complex_smul ht a⁻¹.isUnit
  refine ⟨a', fun X => ?_⟩
  rw [ha', hK]
  calc
    _ = (s : ℂ) • (b * X * bᴴ) := by
      rw [hsc, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hk]
      simp [Matrix.conjTranspose_smul, smul_smul, mul_comm]
    _ = _ := by
      simp [t, b, Matrix.conjTranspose_smul, smul_smul,
        Real.mul_self_sqrt hs.le]

end FiniteMemory
