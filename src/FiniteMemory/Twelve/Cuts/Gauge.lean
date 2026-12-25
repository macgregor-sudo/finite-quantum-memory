module

public import FiniteMemory.Twelve.Cuts.Sums
public import FiniteMemory.Corner.MatrixCP
public import Bridge.Matrix

/-!
Step 9 of the proof of Theorem 6.9, part 2: from a psd factorization of size `d` of the square Hankel
block `(n, n)`, normalized psd factors for all words of length at most `n`, with bounded traces.

Normalization: `P = ∑_{|y| = n} R_y + ε I` (positive definite), `S = √P`, `A_x = S Q_x S`, `B_y = S⁻¹ R_y S⁻¹`.
Then `tr(A_x B_y) = tr(Q_x R_y)`, `tr A_x = rec(x) + ε tr Q_x` and `∑_y tr B_y ≤ d`. Shorter words
get the prefix sums `A^n_u = ∑_{|w| = n - |u|} A_{wu}` and suffix sums `B^n_v = ∑ B_{vw}`. The
printed proof writes `A_u`, `B_v` for the factors `Q_x`, `R_y` and compresses to the range of
`Σ = ∑_v B_v`; the shift by `ε` avoids the compression.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CutsAux

open FiniteMemoryTargets Matrix
open scoped ComplexOrder MatrixOrder

/-- The real trace pairing. -/
def pair {d : ℕ} (X Y : Mat d) : ℝ := (X * Y).trace.re

def pairLeft {d : ℕ} (Y : Mat d) : Mat d →+ ℝ where
  toFun X := pair X Y
  map_zero' := by simp [pair]
  map_add' X X' := by simp [pair, Matrix.add_mul, Matrix.trace_add]

def pairRight {d : ℕ} (X : Mat d) : Mat d →+ ℝ where
  toFun Y := pair X Y
  map_zero' := by simp [pair]
  map_add' Y Y' := by simp [pair, Matrix.mul_add, Matrix.trace_add]

def reTr {d : ℕ} : Mat d →+ ℝ where
  toFun X := X.trace.re
  map_zero' := by simp
  map_add' X X' := by simp [Matrix.trace_add]

def conjBy {d : ℕ} (T : Mat d) : Mat d →+ Mat d where
  toFun X := T * X * T
  map_zero' := by simp
  map_add' X X' := by simp [Matrix.mul_add, Matrix.add_mul]

theorem preSum_psd {d : ℕ} (k : ℕ) {F : List Letter → Mat d} (hF : ∀ y, (F y).PosSemidef)
    (x : List Letter) : (preSum k F x).PosSemidef := by
  induction k generalizing x with
  | zero => exact hF x
  | succ k ih => exact Matrix.posSemidef_sum _ fun a _ => ih _

theorem sufSum_psd {d : ℕ} (k : ℕ) {F : List Letter → Mat d} (hF : ∀ y, (F y).PosSemidef)
    (x : List Letter) : (sufSum k F x).PosSemidef := by
  induction k generalizing x with
  | zero => exact hF x
  | succ k ih => exact Matrix.posSemidef_sum _ fun a _ => ih _

theorem reTr_nonneg {d : ℕ} {X : Mat d} (hX : X.PosSemidef) : 0 ≤ X.trace.re :=
  matrixTrace_nonneg hX

theorem pair_nonneg {d : ℕ} {X Y : Mat d} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ pair X Y :=
  (Complex.nonneg_iff.mp (AlbertChallenge.Bridge.trace_mul_nonneg hX hY)).1

theorem exists_ofFn {n : ℕ} (y : List Letter) (h : y.length = n) :
    ∃ u : Fin n → Letter, List.ofFn u = y := by
  subst h
  exact ⟨y.get, List.ofFn_get y⟩

/-- Extension of word-indexed factors to all lists, by zero off length `n`. -/
def listExt {n d : ℕ} (Q : (Fin n → Letter) → Mat d) (x : List Letter) : Mat d :=
  if h : ∃ u : Fin n → Letter, List.ofFn u = x then Q h.choose else 0

theorem listExt_ofFn {n d : ℕ} (Q : (Fin n → Letter) → Mat d) (u : Fin n → Letter) :
    listExt Q (List.ofFn u) = Q u := by
  have h : ∃ u' : Fin n → Letter, List.ofFn u' = List.ofFn u := ⟨u, rfl⟩
  rw [listExt, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg Q (List.ofFn_injective h.choose_spec)

theorem listExt_psd {n d : ℕ} {Q : (Fin n → Letter) → Mat d} (hQ : ∀ u, (Q u).PosSemidef)
    (x : List Letter) : (listExt Q x).PosSemidef := by
  unfold listExt
  split_ifs with h
  · exact hQ _
  · exact PosSemidef.zero

theorem listExt_trace_le {n d : ℕ} {Q : (Fin n → Letter) → Mat d} (hQ : ∀ u, (Q u).PosSemidef)
    (x : List Letter) : (listExt Q x).trace.re ≤ ∑ u, (Q u).trace.re := by
  unfold listExt
  split_ifs with h
  · exact Finset.single_le_sum (f := fun u => (Q u).trace.re) (fun u _ => reTr_nonneg (hQ u))
      (Finset.mem_univ _)
  · simpa using Finset.sum_nonneg fun u _ => reTr_nonneg (hQ u)

/-- Normalized factors at the Hankel block `(n, n)`, for all words of length at most `n`. -/
theorem gauged_factors (d n : ℕ) (h : HasPSDFactorization (cutTable n n) d) :
    ∃ A B : List Letter → Mat d, (∀ u, (A u).PosSemidef) ∧ (∀ v, (B v).PosSemidef) ∧
      (∀ u v, u.length ≤ n → v.length ≤ n → pair (A u) (B v) = record (u ++ v)) ∧
      (∀ u, (A u).trace.re ≤ record u + 1 / (n + 1)) ∧ (∀ v, (B v).trace.re ≤ d) := by
  obtain ⟨Q, R, hQ, hR, hQR⟩ := h
  let Ql := listExt Q
  let Rl := listExt R
  have hQl : ∀ x, (Ql x).PosSemidef := listExt_psd hQ
  have hRl : ∀ x, (Rl x).PosSemidef := listExt_psd hR
  have hpair : ∀ x y, x.length = n → y.length = n → pair (Ql x) (Rl y) = record (x ++ y) := by
    intro x y hx hy
    obtain ⟨u, rfl⟩ := exists_ofFn x hx
    obtain ⟨v, rfl⟩ := exists_ofFn y hy
    simp only [Ql, Rl, listExt_ofFn]
    exact hQR u v
  let Sig := sufSum n Rl []
  have hSig : Sig.PosSemidef := sufSum_psd n hRl []
  have hQSig : ∀ x, x.length = n → pair (Ql x) Sig = record x := by
    intro x hx
    change pairRight (Ql x) (sufSum n Rl []) = _
    rw [map_sufSum]
    rw [sufSum_congr n (G := fun y => record (x ++ y)) [] fun y hy => by
      simp only [pairRight]
      exact hpair x y hx (by simpa using hy)]
    rw [sufSum_record, List.append_nil]
  let Mb := ∑ u, (Q u).trace.re
  have hMb0 : 0 ≤ Mb := Finset.sum_nonneg fun u _ => reTr_nonneg (hQ u)
  have hMb : ∀ x, (Ql x).trace.re ≤ Mb := listExt_trace_le hQ
  let ε : ℝ := 1 / ((n + 1) * 9 ^ n * (Mb + 1))
  have hε : 0 < ε := by positivity
  let P : Mat d := Sig + (ε : ℂ) • (1 : Mat d)
  have hεpos : (0 : ℂ) < (ε : ℂ) := by exact_mod_cast hε
  have hP : P.PosDef := PosDef.posSemidef_add hSig (PosDef.one.smul hεpos)
  let S : Mat d := CFC.sqrt P
  have hS1 : S.conjTranspose = S := (CFC.sqrt_nonneg P).isSelfAdjoint.star_eq
  have hS2 : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hPu : IsUnit P := hP.isUnit
  have hSu : IsUnit S.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    rw [← hS2] at hPu
    exact isUnit_of_mul_isUnit_left hPu
  let Si : Mat d := S⁻¹
  have hSSi : S * Si = 1 := Matrix.mul_nonsing_inv S hSu
  have hSiS : Si * S = 1 := Matrix.nonsing_inv_mul S hSu
  have hSi1 : Si.conjTranspose = Si := by
    simp only [Si, Matrix.conjTranspose_nonsing_inv, hS1]
  let A' : List Letter → Mat d := fun x => S * Ql x * S
  let B' : List Letter → Mat d := fun y => Si * Rl y * Si
  have hA' : ∀ x, (A' x).PosSemidef := fun x => by
    have := (hQl x).mul_mul_conjTranspose_same S
    rwa [hS1] at this
  have hB' : ∀ y, (B' y).PosSemidef := fun y => by
    have := (hRl y).mul_mul_conjTranspose_same Si
    rwa [hSi1] at this
  have hpair' : ∀ x y, x.length = n → y.length = n → pair (A' x) (B' y) = record (x ++ y) := by
    intro x y hx hy
    rw [← hpair x y hx hy]
    simp only [pair, A', B']
    have e : S * Ql x * S * (Si * Rl y * Si) = S * (Ql x * Rl y * Si) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S Si, hSSi, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc, hSiS, Matrix.mul_one]
  have htrA' : ∀ x, x.length = n → (A' x).trace.re = record x + ε * (Ql x).trace.re := by
    intro x hx
    rw [← hQSig x hx]
    simp only [A', pair]
    rw [show S * Ql x * S = S * (Ql x * S) by rw [Matrix.mul_assoc], Matrix.trace_mul_comm,
      Matrix.mul_assoc, hS2]
    simp only [P, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  have hSumB : sufSum n B' [] = Si * Sig * Si := by
    have := (map_sufSum (conjBy Si) n Rl []).symm
    exact this
  have hPinv : Si * Si = P⁻¹ := by rw [← hS2, Matrix.mul_inv_rev]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hPu)
  have hSigP : Sig = P - (ε : ℂ) • (1 : Mat d) := by simp [P]
  have htrB : (sufSum n B' []).trace.re ≤ d := by
    rw [hSumB, show Si * Sig * Si = Si * (Sig * Si) by rw [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, hPinv, hSigP, Matrix.sub_mul, hPP,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fin, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.natCast_re]
    have := reTr_nonneg hP.inv.posSemidef
    nlinarith [hε]
  let Ah : List Letter → Mat d := fun u =>
    if u.length ≤ n then preSum (n - u.length) A' u else 0
  let Bh : List Letter → Mat d := fun v =>
    if v.length ≤ n then sufSum (n - v.length) B' v else 0
  refine ⟨Ah, Bh, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [Ah]
    split_ifs
    · exact preSum_psd _ hA' _
    · exact PosSemidef.zero
  · intro v
    simp only [Bh]
    split_ifs
    · exact sufSum_psd _ hB' _
    · exact PosSemidef.zero
  · intro u v hu hv
    simp only [Ah, Bh, hu, hv, ite_true]
    change pairLeft (sufSum (n - v.length) B' v) (preSum (n - u.length) A' u) = _
    rw [map_preSum]
    refine (preSum_congr (n - u.length) (G := fun x => record (x ++ v)) u fun x hx => ?_).trans
      (preSum_record _ v u)
    have hxn : x.length = n := by omega
    change pairRight (A' x) (sufSum (n - v.length) B' v) = _
    rw [map_sufSum]
    exact (sufSum_congr (n - v.length) (G := fun y => record (x ++ y)) v fun y hy =>
      hpair' x y hxn (by omega)).trans (sufSum_record _ x v)
  · intro u
    have hrec0 := record_nonneg u
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    simp only [Ah]
    split_ifs with hu
    · change reTr (preSum (n - u.length) A' u) ≤ _
      rw [map_preSum]
      refine (preSum_congr (n - u.length) (G := fun x => record x + ε * (Ql x).trace.re) u
        fun x hx => htrA' x (by omega)).trans_le ?_
      rw [preSum_add, preSum_congr _ (G := fun x => record (x ++ [])) u
        (fun x _ => by rw [List.append_nil]), preSum_record, List.append_nil, preSum_mul]
      have h1 := preSum_le (n - u.length) hMb u
      have h9 : (9 : ℝ) ^ (n - u.length) ≤ 9 ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      have h2 : ε * preSum (n - u.length) (fun x => (Ql x).trace.re) u ≤ 1 / (n + 1) := by
        calc ε * preSum (n - u.length) (fun x => (Ql x).trace.re) u
            ≤ ε * (9 ^ n * (Mb + 1)) := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              calc preSum (n - u.length) (fun x => (Ql x).trace.re) u
                  ≤ 9 ^ (n - u.length) * Mb := h1
                _ ≤ 9 ^ n * (Mb + 1) := by
                  apply mul_le_mul h9 (by linarith) hMb0 (by positivity)
          _ = 1 / (n + 1) := by
              simp only [ε]
              field_simp
      linarith
    · simp only [Matrix.trace_zero, Complex.zero_re]
      positivity
  · intro v
    simp only [Bh]
    split_ifs with hv
    · change reTr (sufSum (n - v.length) B' v) ≤ _
      rw [map_sufSum]
      calc sufSum (n - v.length) (fun y => reTr (B' y)) v
          ≤ sufSum (v.length + (n - v.length)) (fun y => reTr (B' y)) [] :=
            sufSum_le_total _ (fun y => reTr_nonneg (hB' y)) v
        _ = reTr (sufSum n B' []) := by rw [Nat.add_sub_cancel' hv, map_sufSum]
        _ ≤ d := htrB
    · simp
