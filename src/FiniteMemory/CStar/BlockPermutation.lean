module

public import FiniteMemory.CStar.OrderAutomorphism
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace FiniteMemory
open Matrix IsBlockCP
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {r : ℕ} {n : Fin r → ℕ}

private def mask (i : Fin r) : Blocks n →ₗ[ℂ] Blocks n :=
  (LinearMap.single ℂ _ i).comp (LinearMap.proj i)

private theorem mask_self (i : Fin r) (X : Blocks n) : mask i (mask i X) = mask i X := by
  change (Pi.single i ((Pi.single i (X i) : Blocks n) i) : Blocks n) = _
  rw [Pi.single_eq_same]
  rfl

private theorem mask_disjoint {i k : Fin r} (hi : i ≠ k) (X : Blocks n) :
    mask i (mask k X) = 0 := by
  change (Pi.single i ((Pi.single k (X k) : Blocks n) i) : Blocks n) = _
  rw [Pi.single_eq_of_ne hi, Pi.single_zero]

private theorem mask_cp (i : Fin r) : IsBlockCP (mask (n := n) i) := by
  intro m Y hY j
  by_cases h : i = j
  · subst j
    convert hY i using 1
    ext ⟨a,b⟩ ⟨c,d⟩
    change ((Pi.single i (Y a c i) : Blocks n) i) b d = _
    rw [Pi.single_eq_same]
    rfl
  · have h0 : blockMatrix (Y.map (mask i)) j = 0 := by
      ext ⟨a,b⟩ ⟨c,d⟩
      change ((Pi.single i (Y a c i) : Blocks n) j) b d = _
      rw [Pi.single_eq_of_ne (Ne.symm h)]
      rfl
    rw [h0]
    exact Matrix.PosSemidef.zero

/-- A completely positive order automorphism permutes the coordinate masks of the full
matrix summands, including summands of equal size. -/
theorem exists_blockMask_permutation [∀ i, NeZero (n i)] (F : Blocks n ≃ₗ[ℂ] Blocks n)
    (hF : IsBlockCP F) (hG : IsBlockCP F.symm) :
    ∃ π : Equiv.Perm (Fin r), ∀ i (X : Blocks n),
      F (Pi.single i (X i)) = Pi.single (π i) (F X (π i)) := by
  classical
  let T (i : Fin r) := F.toLinearMap.comp ((mask i).comp F.symm.toLinearMap)
  have hT (i : Fin r) : IsBlockCP (T i) := fun m Y hY => hF m _ (mask_cp i m _ (hG m Y hY))
  have hsum (X : Blocks n) : ∑ i, T i X = X := by
    change ∑ i, F (Pi.single i (F.symm X i)) = X
    rw [← map_sum, Finset.univ_sum_single, F.apply_symm_apply]
  choose c hc using fun i j => scalar_on_blocks_of_sum_id T hT hsum j i
  have hrel (i j : Fin r) (X : Blocks n) : F (mask i X) j = c i j • F X j := by
    simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, F.symm_apply_apply] using hc i j (F X)
  have hprod (i k j : Fin r) : F (mask i (mask k (F.symm 1))) j =
      (c i j * c k j) • (1 : ComplexMatrix (n j)) := by
    rw [hrel, hrel, F.apply_symm_apply, smul_smul]
    rfl
  have hid (i j : Fin r) : c i j * c i j = c i j := by
    have he := hprod i i j
    rw [mask_self, hrel, F.apply_symm_apply] at he
    simpa using congrArg (fun M : ComplexMatrix (n j) => M 0 0) he.symm
  have horth {i k : Fin r} (h : i ≠ k) (j : Fin r) : c i j * c k j = 0 := by
    have he := hprod i k j
    rw [mask_disjoint h, map_zero] at he
    simpa using congrArg (fun M : ComplexMatrix (n j) => M 0 0) he.symm
  have hn (i : Fin r) : ∃ j, c i j ≠ 0 := by
    by_contra! h0
    let y : Blocks n := Pi.single i 1
    have hy : mask i y = y := by
      change (Pi.single i ((Pi.single i (1 : ComplexMatrix (n i)) : Blocks n) i) : Blocks n) = _
      rw [Pi.single_eq_same]
    have hFy : F y = 0 := funext fun j => by rw [← hy, hrel, h0, zero_smul]; rfl
    have he := F.injective (hFy.trans F.map_zero.symm)
    simpa [y] using congrArg (fun v : Blocks n => v i 0 0) he
  choose dest hdest using hn
  have inj : Function.Injective dest := by
    intro i k h
    by_contra hn
    exact (mul_ne_zero (hdest i) (h ▸ hdest k)) (horth hn (dest i))
  have surj := Finite.surjective_of_injective inj
  let π := Equiv.ofBijective dest ⟨inj,surj⟩
  refine ⟨π, fun i X => funext (fun j => ?_)⟩
  change F (mask i X) j = (Pi.single (dest i) (F X (dest i)) : Blocks n) j
  rw [hrel]
  by_cases h : dest i = j
  · subst j
    have h1 : c i (dest i) = 1 := (mul_left_cancel₀ (hdest i)) ((hid i _).trans (mul_one _).symm)
    rw [h1, one_smul, Pi.single_eq_same]
  · obtain ⟨k,hk⟩ := surj j
    have hik : i ≠ k := fun eq => h (eq ▸ hk)
    have hj : c k j ≠ 0 := hk ▸ hdest k
    rw [(mul_eq_zero.mp (horth hik j)).resolve_right hj, zero_smul, Pi.single_eq_of_ne (Ne.symm h)]

private theorem blockCP_power {F : Blocks n ≃ₗ[ℂ] Blocks n} (hF : IsBlockCP F) (m : ℕ) :
    IsBlockCP (F ^ m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    rw [pow_succ']
    exact fun k Y h => hF k _ (ih k Y h)

/-- Taking the number of block permutations as an exponent removes permutations while
retaining the same group of matrices. Each surviving block action is an invertible congruence. -/
theorem block_congruence_pow_factorial [∀ i, NeZero (n i)] (F : Blocks n ≃ₗ[ℂ] Blocks n)
    (hF : IsBlockCP F) (hG : IsBlockCP F.symm) :
    ∃ a : (Blocks n)ˣ, ∀ X i, ((F ^ r.factorial) X) i =
      (a : Blocks n) i * X i * ((a : Blocks n) i)ᴴ := by
  classical
  obtain ⟨π,hπ⟩ := exists_blockMask_permutation F hF hG
  have hp (m : ℕ) (i : Fin r) (X : Blocks n) :
      (F ^ m) (mask i X) = mask ((π ^ m) i) ((F ^ m) X) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      change F ((F ^ m) (mask i X)) = mask (π ((π ^ m) i)) (F ((F ^ m) X))
      rw [ih]
      exact hπ _ _
  have hπ1 : π ^ r.factorial = 1 := by
    simpa only [Fintype.card_perm, Fintype.card_fin] using (pow_card_eq_one (x := π))
  let E := F ^ r.factorial
  have hm (i : Fin r) (X : Blocks n) : E (mask i X) = mask i (E X) := by
    simpa only [hπ1, Equiv.Perm.one_apply] using hp r.factorial i X
  have ecp : IsBlockCP E := blockCP_power hF _
  have ecp' : IsBlockCP E.symm := by
    change IsBlockCP ((F ^ r.factorial)⁻¹ : Blocks n ≃ₗ[ℂ] Blocks n)
    rw [← inv_pow]
    exact blockCP_power hG _
  have atBlock (i : Fin r) : ∃ a : (ComplexMatrix (n i))ˣ, ∀ X : Blocks n,
      E X i = (a : ComplexMatrix (n i)) * X i * (a : ComplexMatrix (n i))ᴴ := by
    let T := (entry E.toLinearMap i i).toContinuousLinearMap
    let S := (entry E.symm.toLinearMap i i).toContinuousLinearMap
    have ht : IsCP T := (Chains.isRectCP_iff_rectAmplifiesPositive _).mp (entry_cp ecp i i)
    have hs : IsCP S := (Chains.isRectCP_iff_rectAmplifiesPositive _).mp (entry_cp ecp' i i)
    have hst (Y : ComplexMatrix (n i)) : S (T Y) = Y := by
      let w : Blocks n := Pi.single i Y
      have hw : mask i w = w := by
        change (Pi.single i ((Pi.single i Y : Blocks n) i) : Blocks n) = w
        rw [Pi.single_eq_same]
      change E.symm (mask i (E w)) i = Y
      rw [← hm, hw, E.symm_apply_apply]
      exact Pi.single_eq_same ..
    obtain ⟨a,ha⟩ := congruence_of_cp_leftInverse T S ht hs hst
    refine ⟨a,fun X => ?_⟩
    have he := congrFun (hm i X) i
    change T (X i) = (Pi.single i (E X i) : Blocks n) i at he
    rw [Pi.single_eq_same, ha] at he
    exact he.symm
  choose a ha using atBlock
  let A : (Blocks n)ˣ := ⟨fun i => a i, fun i => ↑(a i)⁻¹,
    funext fun i => (a i).val_inv, funext fun i => (a i).inv_val⟩
  exact ⟨A, fun X i => ha i X⟩

end FiniteMemory
