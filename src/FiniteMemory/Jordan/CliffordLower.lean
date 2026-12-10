module

public import FiniteMemory.Jordan.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.NoncommRing

/-! The size lower bound for a complex representation of Clifford generators.
The first two involutions split the space into two equal-dimensional
eigenspaces. Multiplying each remaining generator by the second involution
and by `I` gives a new Clifford family on the first eigenspace. -/

@[expose] public section
noncomputable section

open Module

namespace FiniteMemory.Jordan

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem involution_pair_finrank {A B : End ℂ V}
    (hA : A * A = 1) (hB : B * B = 1) (hAB : A * B = -(B * A)) :
    finrank ℂ V = 2 * finrank ℂ (A.eigenspace 1) := by
  let P := A.eigenspace 1
  let N := A.eigenspace (-1)
  have hA' (v : V) : A (A v) = v := LinearMap.congr_fun hA v
  have hB' (v : V) : B (B v) = v := LinearMap.congr_fun hB v
  have hAB' (v : V) : A (B v) = -(B (A v)) := LinearMap.congr_fun hAB v
  have hmapP {v : V} (hv : v ∈ P) : B v ∈ N := by
    apply End.mem_eigenspace_iff.mpr
    rw [hAB', End.mem_eigenspace_iff.mp hv, one_smul, neg_one_smul]
  have hmapN {v : V} (hv : v ∈ N) : B v ∈ P := by
    apply End.mem_eigenspace_iff.mpr
    rw [hAB', End.mem_eigenspace_iff.mp hv, neg_one_smul, map_neg, neg_neg, one_smul]
  let e : P ≃ₗ[ℂ] N :=
    { toFun := fun v => ⟨B v.val, hmapP v.property⟩
      invFun := fun v => ⟨B v.val, hmapN v.property⟩
      left_inv := fun v => Subtype.ext (hB' v.val)
      right_inv := fun v => Subtype.ext (hB' v.val)
      map_add' := fun x y => Subtype.ext (map_add B x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul B a x.val) }
  have hdis : Disjoint P N := by
    rw [disjoint_iff_inf_le]
    rintro v ⟨hvP, hvN⟩
    rw [Submodule.mem_bot]
    by_contra hv0
    have h := (End.mem_eigenspace_iff.mp hvP).symm.trans (End.mem_eigenspace_iff.mp hvN)
    have hh := smul_left_injective ℂ hv0 h
    norm_num at hh
  have htop : P ⊔ N = ⊤ := by
    apply top_unique
    intro v _
    apply Submodule.mem_sup.mpr
    let p := (1 / 2 : ℂ) • (v + A v)
    let q := (1 / 2 : ℂ) • (v - A v)
    refine ⟨p, End.mem_eigenspace_iff.mpr ?_, q, End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · simp only [p, map_smul, map_add, hA', one_smul]
      module
    · simp only [q, map_smul, map_sub, hA', neg_one_smul]
      module
    · dsimp only [p, q]
      module
  have h := Submodule.finrank_sup_add_finrank_inf_eq P N
  rw [htop, hdis.eq_bot, finrank_top, finrank_bot, add_zero, ← e.finrank_eq] at h
  simpa only [two_mul] using h

/-- Any nonzero complex module carrying `2k` pairwise anticommuting
involutions has dimension at least `2^k`. -/
theorem two_pow_le_finrank_of_clifford (k : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V],
      ∀ X : Fin (2 * k) → End ℂ V, (∀ i, X i * X i = 1) →
        (∀ i j, i ≠ j → X i * X j = -(X j * X i)) → 2 ^ k ≤ finrank ℂ V := by
  induction k with
  | zero =>
    intro V _ _ _ _ _ _ _
    simpa only [pow_zero, Nat.one_le_iff_ne_zero] using (Module.finrank_pos (R := ℂ) (M := V)).ne'
  | succ k ih =>
    intro V _ _ _ _ X hX hc
    let u : Fin (2 * (k + 1)) := ⟨0, by omega⟩
    let v : Fin (2 * (k + 1)) := ⟨1, by omega⟩
    let j (i : Fin (2 * k)) : Fin (2 * (k + 1)) := ⟨i.val + 2, by omega⟩
    let A := X u
    let B := X v
    let P := A.eigenspace 1
    have huv : u ≠ v := by intro h; exact (by decide : 0 ≠ (1 : ℕ)) (congrArg Fin.val h)
    have huj (i : Fin (2 * k)) : u ≠ j i := by intro h; have hh := congrArg Fin.val h; change 0 = i.val + 2 at hh; omega
    have hvj (i : Fin (2 * k)) : v ≠ j i := by intro h; have hh := congrArg Fin.val h; change 1 = i.val + 2 at hh; omega
    have hj {i l : Fin (2 * k)} (h : i ≠ l) : j i ≠ j l := by
      intro h'
      apply h
      apply Fin.ext
      have he := congrArg Fin.val h'
      change i.val + 2 = l.val + 2 at he
      omega
    have hB : B * B = 1 := hX v
    have hdim : finrank ℂ V = 2 * finrank ℂ P := involution_pair_finrank (hX u) hB (hc u v huv)
    have hp : 0 < finrank ℂ P := by
      have hh : 0 < finrank ℂ V := Module.finrank_pos
      omega
    let : Nontrivial P := finrank_pos_iff.mp hp
    let Y₀ (i : Fin (2 * k)) := Complex.I • (B * X (j i))
    have hcomm (i : Fin (2 * k)) : Commute A (Y₀ i) := by
      have hAB : A * B = -(B * A) := hc u v huv
      have hAC : A * X (j i) = -(X (j i) * A) := hc u (j i) (huj i)
      change A * (Complex.I • (B * X (j i))) = (Complex.I • (B * X (j i))) * A
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc, hAB, neg_mul,
        mul_assoc B A, hAC, mul_neg, neg_neg, ← mul_assoc]
    have hrestrict (i : Fin (2 * k)) : Set.MapsTo (Y₀ i) P P := by
      intro x hx
      apply End.mem_eigenspace_iff.mpr
      change A (Y₀ i x) = (1 : ℂ) • Y₀ i x
      have he := LinearMap.congr_fun (hcomm i).eq x
      change A (Y₀ i x) = Y₀ i (A x) at he
      rw [he, End.mem_eigenspace_iff.mp hx, map_smul]
    let Y (i : Fin (2 * k)) : End ℂ P := (Y₀ i).restrict (hrestrict i)
    have hprod (i l : Fin (2 * k)) : Y₀ i * Y₀ l = X (j i) * X (j l) := by
      have hCB : X (j i) * B = -(B * X (j i)) := hc (j i) v (hvj i).symm
      have hpair : (B * X (j i)) * (B * X (j l)) = -(X (j i) * X (j l)) := by
        rw [← mul_assoc, mul_assoc B (X (j i)) B, hCB, mul_neg, ← mul_assoc B B,
          hB, one_mul, neg_mul]
      simp only [Y₀, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        ← pow_two Complex.I, Complex.I_sq, hpair, neg_one_smul, neg_neg]
    have hY (i : Fin (2 * k)) : Y i * Y i = 1 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (Y₀ i * Y₀ i) x.val = x.val
      rw [hprod, hX, one_apply_eq_self]
    have hYc (i l : Fin (2 * k)) (hil : i ≠ l) : Y i * Y l = -(Y l * Y i) := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (Y₀ i * Y₀ l) x.val = (-(Y₀ l * Y₀ i)) x.val
      rw [hprod, hprod, hc (j i) (j l) (hj hil)]
    have hlow := ih Y hY hYc
    rw [hdim, pow_succ, Nat.mul_comm (2 ^ k) 2]
    exact Nat.mul_le_mul_left 2 hlow

theorem spin_finrank_lower_bound {m : ℕ} [Nontrivial V]
    (X : Fin m → End ℂ V) (hX : ∀ i, X i * X i = 1)
    (hcomm : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) :
    2 ^ (m / 2) ≤ finrank ℂ V := by
  let j (i : Fin (2 * (m / 2))) : Fin m := ⟨i.val, by omega⟩
  exact two_pow_le_finrank_of_clifford (m / 2) (fun i => X (j i)) (fun i => hX (j i))
    (fun i l h => hcomm (j i) (j l) (fun he => h
      (Fin.ext (congrArg (fun a : Fin m => a.val) he))))

end FiniteMemory.Jordan
