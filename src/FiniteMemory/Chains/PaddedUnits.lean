module

public import FiniteMemory.Chains.RecurrentSemigroup
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

namespace FiniteMemory.Chains

open AlbertSequential FiniteMemory.Albert FiniteMemory.Tools

abbrev AlbertEnd := Module.End ℝ Glennie.Albert

def nineLetterExponentUnit (a : NineLetter) : AlbertEndˣ :=
  expEndUnit (Jordan.Native.data.product.product (nineLetterExpCenter a))

def exponentWord (w : List NineLetter) : AlbertEndˣ := (w.map nineLetterExponentUnit).prod

private def transportEnd : Module.End ℝ Albert →* AlbertEnd where
  toFun g := Jordan.Native.coordinateEquiv.toLinearMap.comp
    (g.comp Jordan.Native.coordinateEquiv.symm.toLinearMap)
  map_one' := LinearMap.ext fun x => Jordan.Native.coordinateEquiv.apply_symm_apply x
  map_mul' f g := by
    ext1 x
    change Jordan.Native.coordinateEquiv (f (g (Jordan.Native.coordinateEquiv.symm x))) =
      Jordan.Native.coordinateEquiv (f (Jordan.Native.coordinateEquiv.symm
        (Jordan.Native.coordinateEquiv (g (Jordan.Native.coordinateEquiv.symm x)))))
    rw [LinearEquiv.symm_apply_apply]

private theorem transportEnd_smul (c : ℝ) (g : Module.End ℝ Albert) :
    transportEnd (c • g) = c • transportEnd g := by
  ext1 x
  exact Jordan.Native.coordinateEquiv.map_smul c (g (Jordan.Native.coordinateEquiv.symm x))

theorem hilbertFutureMap_eq_exponentWord (w : List NineLetter) :
    (hilbertFutureMap w).toLinearMap =
      nineLetterExponentScalar ^ w.length • (exponentWord w : AlbertEnd) := by
  change transportEnd (wordMap nineLetterMap w.reverse) = _
  induction w with
  | nil => simp [exponentWord]
  | cons a w ih =>
    have ha : transportEnd (nineLetterMap a) = nineLetterExponentScalar • (nineLetterExponentUnit a : AlbertEnd) := by
      ext1 x
      change Jordan.Native.coordinateEquiv (nineLetterMap a (Jordan.Native.coordinateEquiv.symm x)) =
        nineLetterExponentScalar • (expEnd (Jordan.Native.data.product.product (nineLetterExpCenter a))) x
      rw [nineLetterMap_exponential, LinearEquiv.apply_symm_apply]
    rw [List.reverse_cons, wordMap_append, wordMap_cons, wordMap_nil, one_mul, map_mul, ih, ha,
      smul_mul_smul, ← pow_succ']
    rfl

private theorem exponentScalar_pow_three : nineLetterExponentScalar^3 = (1/1458 : ℝ) := by
  unfold nineLetterExponentScalar nineLetterExponentScale
  rw [mul_pow, ← Real.exp_nat_mul]
  rw [show (↑(3:ℕ) : ℝ) * (2*Real.log 2 / 3) = (↑(2:ℕ) : ℝ) * Real.log 2 by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

private theorem exponentWord_cycle (i : Fin 3) :
    exponentWord [(i,0), (i,1), (i,2)] = 1 := by
  apply Units.ext
  let w : List NineLetter := [(i,0), (i,1), (i,2)]
  have hp := hilbertFutureMap_eq_exponentWord w
  change transportEnd (wordMap nineLetterMap w.reverse) =
    nineLetterExponentScalar^3 • (exponentWord w : AlbertEnd) at hp
  rw [nineLetter_reverse_scalar w _ (nineLetter_cycle i), transportEnd_smul, map_one, exponentScalar_pow_three] at hp
  exact (smul_right_injective AlbertEnd (by norm_num : (1/1458 : ℝ) ≠ 0)) hp.symm

private def complementaryWord (i j : Fin 3) : List NineLetter :=
  Fin.cases [(i,1), (i,2)] (Fin.cases [(i,2), (i,0)] (fun _ => [(i,0), (i,1)])) j

private theorem complementaryWord_length (i j : Fin 3) : (complementaryWord i j).length = 2 := by
  fin_cases j <;> rfl

private theorem complementaryWord_inverse (i j : Fin 3) :
    exponentWord (complementaryWord i j) = (nineLetterExponentUnit (i,j))⁻¹ := by
  let a := nineLetterExponentUnit (i,0)
  let b := nineLetterExponentUnit (i,1)
  let c := nineLetterExponentUnit (i,2)
  have habc : a*(b*c) = 1 := by
    simpa only [exponentWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      using exponentWord_cycle i
  have ha : b*c = a⁻¹ := calc
    _ = a⁻¹*(a*(b*c)) := by group
    _ = _ := by rw [habc, mul_one]
  have hb : c*a = b⁻¹ := calc
    _ = b⁻¹*((b*c)*a) := by group
    _ = _ := by rw [ha, inv_mul_cancel, mul_one]
  have hc : a*b = c⁻¹ := calc
    _ = c⁻¹*((c*a)*b) := by group
    _ = _ := by rw [hb, inv_mul_cancel, mul_one]
  fin_cases j
  · change exponentWord [(i,1), (i,2)] = a⁻¹
    simpa [exponentWord, b, c] using ha
  · change exponentWord [(i,2), (i,0)] = b⁻¹
    simpa [exponentWord, c, a] using hb
  · change exponentWord [(i,0), (i,1)] = c⁻¹
    simpa [exponentWord, a, b] using hc

/-- Every inverse normalized letter is the action of its two cyclic complement outcomes. -/
theorem exists_exponentWord_eq_inverse (a : NineLetter) :
    ∃ w, exponentWord w = (nineLetterExponentUnit a)⁻¹ :=
  ⟨complementaryWord a.1 a.2, complementaryWord_inverse a.1 a.2⟩

private def repeatWord (w : List NineLetter) (n : ℕ) := (List.replicate n w).flatten

private theorem repeatWord_length (w : List NineLetter) (n : ℕ) :
    (repeatWord w n).length = n*w.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    change (w ++ repeatWord w n).length = (n+1)*w.length
    rw [List.length_append, ih, Nat.add_mul, one_mul, Nat.add_comm]

private theorem exponentWord_repeat (w : List NineLetter) (n : ℕ) :
    exponentWord (repeatWord w n) = exponentWord w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change exponentWord (w ++ repeatWord w n) = _
    rw [exponentWord, List.map_append, List.prod_append,
      show (List.map nineLetterExponentUnit (repeatWord w n)).prod = exponentWord (repeatWord w n) from rfl,
      ih, pow_succ']
    rfl

/-- Every sixth generator power is a unit of the image of the intertwining semigroup. The inverse
uses six repetitions of its cyclic complement. -/
theorem nineLetterExponentUnit_pow_six_mem_units {r : ℕ} {D : QuotientDatum r Glennie.Albert}
    (P : IntertwiningSemigroup D)
    (h : ∀ (w : List NineLetter) (ell : ℕ), w.length = 6*ell → ∀ t : ℝ, 0 < t →
      t • (hilbertFutureMap w).toLinearMap ∈ P.projected) (a : NineLetter) :
    nineLetterExponentUnit a ^ 6 ∈ P.units := by
  have hw (w : List NineLetter) (ell : ℕ) (hw : w.length = 6*ell) :
      (exponentWord w : AlbertEnd) ∈ P.projected := by
    let t := nineLetterExponentScalar^w.length
    have ht : 0 < t := pow_pos nineLetterExponentScalar_pos _
    have hm := h w ell hw t⁻¹ (inv_pos.mpr ht)
    rw [hilbertFutureMap_eq_exponentWord, ← show t = nineLetterExponentScalar^w.length from rfl,
      smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hm
    exact hm
  refine ⟨?_, ?_⟩
  · have hm := hw (repeatWord [a] 6) 1 (by rw [repeatWord_length]; rfl)
    rw [exponentWord_repeat] at hm
    simpa [exponentWord] using hm
  · have hm := hw (repeatWord (complementaryWord a.1 a.2) 6) 2
      (by rw [repeatWord_length, complementaryWord_length])
    rw [exponentWord_repeat, complementaryWord_inverse, inv_pow] at hm
    exact hm

end FiniteMemory.Chains
