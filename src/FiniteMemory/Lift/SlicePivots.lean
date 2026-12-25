module

public import FiniteMemory.Lift.SlicePolarization
public import FiniteMemory.Albert.Coordinates

/-! Sparse exact integer certificates for the 48 real coordinates. The
decoder lists read from the specified entries and the witness lists form
linear combinations of the polarized coefficients, scaled by eight. -/

@[expose] public section
noncomputable section

namespace FiniteMemory.Lift

open scoped Matrix BigOperators

private abbrev SliceEntry := BlockIndex × BlockIndex × Bool

private def pivotEntries : Array SliceEntry := #[
  (.inl (), .inl (), false),
  (.inl (), .inr (.inl 0), false),
  (.inl (), .inr (.inl 0), true),
  (.inl (), .inr (.inl 1), false),
  (.inl (), .inr (.inl 1), true),
  (.inl (), .inr (.inl 2), false),
  (.inl (), .inr (.inl 2), true),
  (.inl (), .inr (.inl 3), false),
  (.inl (), .inr (.inl 3), true),
  (.inl (), .inr (.inl 4), false),
  (.inl (), .inr (.inl 4), true),
  (.inl (), .inr (.inl 5), false),
  (.inl (), .inr (.inl 5), true),
  (.inl (), .inr (.inl 6), false),
  (.inl (), .inr (.inl 6), true),
  (.inl (), .inr (.inr 0), false),
  (.inl (), .inr (.inr 0), true),
  (.inl (), .inr (.inr 1), false),
  (.inl (), .inr (.inr 1), true),
  (.inl (), .inr (.inr 2), false),
  (.inl (), .inr (.inr 2), true),
  (.inl (), .inr (.inr 3), false),
  (.inl (), .inr (.inr 3), true),
  (.inr (.inl 0), .inr (.inl 0), false),
  (.inr (.inl 0), .inr (.inr 0), false),
  (.inr (.inl 0), .inr (.inr 0), true),
  (.inr (.inl 0), .inr (.inr 1), false),
  (.inr (.inl 0), .inr (.inr 1), true),
  (.inr (.inl 0), .inr (.inr 2), false),
  (.inr (.inl 0), .inr (.inr 2), true),
  (.inr (.inl 0), .inr (.inr 3), false),
  (.inr (.inl 0), .inr (.inr 3), true),
  (.inr (.inl 1), .inr (.inl 2), true),
  (.inr (.inl 1), .inr (.inl 3), true),
  (.inr (.inl 1), .inr (.inl 4), true),
  (.inr (.inl 1), .inr (.inl 5), true),
  (.inr (.inl 1), .inr (.inl 6), true),
  (.inr (.inl 2), .inr (.inl 3), true),
  (.inr (.inl 2), .inr (.inl 4), true),
  (.inr (.inl 2), .inr (.inl 5), true),
  (.inr (.inl 2), .inr (.inl 6), true),
  (.inr (.inl 3), .inr (.inl 4), true),
  (.inr (.inl 3), .inr (.inl 5), true),
  (.inr (.inl 3), .inr (.inl 6), true),
  (.inr (.inl 4), .inr (.inl 5), true),
  (.inr (.inl 4), .inr (.inl 6), true),
  (.inr (.inl 5), .inr (.inl 6), true),
  (.inr (.inr 0), .inr (.inr 0), false)]

private def decoderData : Array (List (Fin 48 × ℤ)) := #[
  [(0, 1)],
  [],
  [(1, 1)],
  [(2, 1)],
  [(3, 1)],
  [(4, 1)],
  [(5, 1)],
  [(6, 1)],
  [(7, 1)],
  [(8, 1)],
  [(9, 1)],
  [(10, 1)],
  [(11, 1)],
  [(12, 1)],
  [(13, 1)],
  [(14, 1)],
  [(15, 1)],
  [(16, 1)],
  [(17, 1)],
  [(18, 1)],
  [(19, 1)],
  [(20, 1)],
  [(21, 1)],
  [(22, 1)],
  [(1, 1)],
  [(2, -1)],
  [(23, 1)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(24, 1)],
  [(25, 1)],
  [(26, 1)],
  [(27, 1)],
  [(28, 1)],
  [(29, 1)],
  [(30, 1)],
  [(31, 1)],
  [(3, 1)],
  [(4, -1)],
  [],
  [],
  [(23, 1)],
  [],
  [],
  [(32, 1)],
  [],
  [(33, 1)],
  [],
  [(34, 1)],
  [],
  [(35, 1)],
  [],
  [(36, 1)],
  [(27, 1)],
  [(26, 1)],
  [(25, -1)],
  [(24, -1)],
  [(31, 1)],
  [(30, 1)],
  [(29, -1)],
  [(28, -1)],
  [(5, 1)],
  [(6, -1)],
  [],
  [],
  [],
  [(32, -1)],
  [(23, 1)],
  [],
  [],
  [(37, 1)],
  [],
  [(38, 1)],
  [],
  [(39, 1)],
  [],
  [(40, 1)],
  [(26, -1)],
  [(27, 1)],
  [(24, 1)],
  [(25, -1)],
  [(30, 1)],
  [(31, -1)],
  [(28, -1)],
  [(29, 1)],
  [(7, 1)],
  [(8, -1)],
  [],
  [],
  [],
  [(33, -1)],
  [],
  [(37, -1)],
  [(23, 1)],
  [],
  [],
  [(41, 1)],
  [],
  [(42, 1)],
  [],
  [(43, 1)],
  [(29, 1)],
  [(28, 1)],
  [(31, -1)],
  [(30, -1)],
  [(25, -1)],
  [(24, -1)],
  [(27, 1)],
  [(26, 1)],
  [(9, 1)],
  [(10, -1)],
  [],
  [],
  [],
  [(34, -1)],
  [],
  [(38, -1)],
  [],
  [(41, -1)],
  [(23, 1)],
  [],
  [],
  [(44, 1)],
  [],
  [(45, 1)],
  [(28, -1)],
  [(29, 1)],
  [(30, -1)],
  [(31, 1)],
  [(24, 1)],
  [(25, -1)],
  [(26, 1)],
  [(27, -1)],
  [(11, 1)],
  [(12, -1)],
  [],
  [],
  [],
  [(35, -1)],
  [],
  [(39, -1)],
  [],
  [(42, -1)],
  [],
  [(44, -1)],
  [(23, 1)],
  [],
  [],
  [(46, 1)],
  [(31, 1)],
  [(30, 1)],
  [(29, 1)],
  [(28, 1)],
  [(27, -1)],
  [(26, -1)],
  [(25, -1)],
  [(24, -1)],
  [(13, 1)],
  [(14, -1)],
  [],
  [],
  [],
  [(36, -1)],
  [],
  [(40, -1)],
  [],
  [(43, -1)],
  [],
  [(45, -1)],
  [],
  [(46, -1)],
  [(23, 1)],
  [],
  [(30, 1)],
  [(31, -1)],
  [(28, -1)],
  [(29, 1)],
  [(26, 1)],
  [(27, -1)],
  [(24, -1)],
  [(25, 1)],
  [(15, 1)],
  [(16, -1)],
  [(24, 1)],
  [(25, -1)],
  [(27, 1)],
  [(26, -1)],
  [(26, -1)],
  [(27, -1)],
  [(29, 1)],
  [(28, -1)],
  [(28, -1)],
  [(29, -1)],
  [(31, 1)],
  [(30, -1)],
  [(30, 1)],
  [(31, 1)],
  [(47, 1)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(17, 1)],
  [(18, -1)],
  [(26, 1)],
  [(27, -1)],
  [(25, -1)],
  [(24, 1)],
  [(24, 1)],
  [(25, 1)],
  [(31, -1)],
  [(30, 1)],
  [(30, -1)],
  [(31, -1)],
  [(29, 1)],
  [(28, -1)],
  [(28, -1)],
  [(29, -1)],
  [],
  [],
  [(47, 1)],
  [],
  [],
  [],
  [],
  [],
  [(19, 1)],
  [(20, -1)],
  [(28, 1)],
  [(29, -1)],
  [(31, 1)],
  [(30, -1)],
  [(30, 1)],
  [(31, 1)],
  [(25, -1)],
  [(24, 1)],
  [(24, 1)],
  [(25, 1)],
  [(27, -1)],
  [(26, 1)],
  [(26, 1)],
  [(27, 1)],
  [],
  [],
  [],
  [],
  [(47, 1)],
  [],
  [],
  [],
  [(21, 1)],
  [(22, -1)],
  [(30, 1)],
  [(31, -1)],
  [(29, -1)],
  [(28, 1)],
  [(28, -1)],
  [(29, -1)],
  [(27, 1)],
  [(26, -1)],
  [(26, 1)],
  [(27, 1)],
  [(25, -1)],
  [(24, 1)],
  [(24, -1)],
  [(25, -1)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(47, 1)],
  []]

private def witnessData : Array (List ((RowIndex × RowIndex) × ℤ)) := #[
  [((.inl 0, .inl 0), 4)],
  [((.inl 0, .inr (.inl 1)), 8)],
  [((.inl 0, .inr (.inl 0)), 8)],
  [((.inl 0, .inr (.inl 2)), -4), ((.inl 4, .inr (.inl 6)), -4)],
  [((.inl 0, .inr (.inl 3)), -4), ((.inl 4, .inr (.inl 7)), 4)],
  [((.inl 0, .inr (.inl 3)), -4), ((.inl 4, .inr (.inl 7)), -4)],
  [((.inl 0, .inr (.inl 2)), 4), ((.inl 4, .inr (.inl 6)), -4)],
  [((.inl 0, .inr (.inl 4)), -4), ((.inl 2, .inr (.inl 6)), 4)],
  [((.inl 0, .inr (.inl 5)), -4), ((.inl 2, .inr (.inl 7)), -4)],
  [((.inl 0, .inr (.inl 5)), -4), ((.inl 2, .inr (.inl 7)), 4)],
  [((.inl 0, .inr (.inl 4)), 4), ((.inl 2, .inr (.inl 6)), 4)],
  [((.inl 0, .inr (.inl 6)), -4), ((.inl 2, .inr (.inl 4)), -4)],
  [((.inl 0, .inr (.inl 7)), 4), ((.inl 2, .inr (.inl 5)), -4)],
  [((.inl 0, .inr (.inl 7)), -4), ((.inl 2, .inr (.inl 5)), -4)],
  [((.inl 0, .inr (.inl 6)), -4), ((.inl 2, .inr (.inl 4)), 4)],
  [((.inl 0, .inr (.inr ())), 8)],
  [((.inl 1, .inr (.inr ())), 8)],
  [((.inl 2, .inr (.inr ())), 8)],
  [((.inl 3, .inr (.inr ())), 8)],
  [((.inl 4, .inr (.inr ())), 8)],
  [((.inl 5, .inr (.inr ())), 8)],
  [((.inl 6, .inr (.inr ())), 8)],
  [((.inl 7, .inr (.inr ())), -8)],
  [((.inr (.inl 0), .inr (.inl 0)), 1), ((.inr (.inl 2), .inr (.inl 2)), 1), ((.inr (.inl 4), .inr (.inl 4)), 1), ((.inr (.inl 6), .inr (.inl 6)), 1)],
  [((.inr (.inl 1), .inr (.inr ())), 8)],
  [((.inr (.inl 0), .inr (.inr ())), -8)],
  [((.inr (.inl 3), .inr (.inr ())), 8)],
  [((.inr (.inl 2), .inr (.inr ())), -8)],
  [((.inr (.inl 5), .inr (.inr ())), 8)],
  [((.inr (.inl 4), .inr (.inr ())), -8)],
  [((.inr (.inl 7), .inr (.inr ())), -8)],
  [((.inr (.inl 6), .inr (.inr ())), -8)],
  [((.inr (.inl 0), .inr (.inl 0)), -1), ((.inr (.inl 2), .inr (.inl 2)), -1), ((.inr (.inl 4), .inr (.inl 4)), 1), ((.inr (.inl 6), .inr (.inl 6)), 1)],
  [((.inr (.inl 0), .inr (.inl 7)), -2), ((.inr (.inl 2), .inr (.inl 5)), 2)],
  [((.inr (.inl 0), .inr (.inl 6)), 2), ((.inr (.inl 2), .inr (.inl 4)), -2)],
  [((.inr (.inl 0), .inr (.inl 5)), -2), ((.inr (.inl 2), .inr (.inl 7)), -2)],
  [((.inr (.inl 0), .inr (.inl 4)), 2), ((.inr (.inl 2), .inr (.inl 6)), 2)],
  [((.inr (.inl 0), .inr (.inl 6)), 2), ((.inr (.inl 2), .inr (.inl 4)), 2)],
  [((.inr (.inl 0), .inr (.inl 7)), 2), ((.inr (.inl 2), .inr (.inl 5)), 2)],
  [((.inr (.inl 0), .inr (.inl 4)), -2), ((.inr (.inl 2), .inr (.inl 6)), 2)],
  [((.inr (.inl 0), .inr (.inl 5)), -2), ((.inr (.inl 2), .inr (.inl 7)), 2)],
  [((.inr (.inl 0), .inr (.inl 0)), -1), ((.inr (.inl 2), .inr (.inl 2)), 1), ((.inr (.inl 4), .inr (.inl 4)), -1), ((.inr (.inl 6), .inr (.inl 6)), 1)],
  [((.inr (.inl 0), .inr (.inl 3)), 2), ((.inr (.inl 4), .inr (.inl 7)), -2)],
  [((.inr (.inl 0), .inr (.inl 2)), -2), ((.inr (.inl 4), .inr (.inl 6)), 2)],
  [((.inr (.inl 0), .inr (.inl 2)), 2), ((.inr (.inl 4), .inr (.inl 6)), 2)],
  [((.inr (.inl 0), .inr (.inl 3)), 2), ((.inr (.inl 4), .inr (.inl 7)), 2)],
  [((.inr (.inl 0), .inr (.inl 0)), 1), ((.inr (.inl 2), .inr (.inl 2)), -1), ((.inr (.inl 4), .inr (.inl 4)), -1), ((.inr (.inl 6), .inr (.inl 6)), 1)],
  [((.inr (.inr ()), .inr (.inr ())), 4)]]

private def blockNumber (b : BlockIndex) : ℕ :=
  b.elim (fun _ => 0) (Sum.elim (fun i => i.val + 1) (fun i => i.val + 8))

private def selected (i : Fin 48) : SliceEntry := pivotEntries[i.val]!

private def decoder (e : SliceEntry) : List (Fin 48 × ℤ) :=
  decoderData[(blockNumber e.1 * 12 + blockNumber e.2.1) * 2 +
    (if e.2.2 then 1 else 0)]!

private def witness (i : Fin 48) : List ((RowIndex × RowIndex) × ℤ) :=
  witnessData[i.val]!

private def coeffEntry (a : RowIndex × RowIndex) (e : SliceEntry) : ℤ :=
  let x := coeffMatrix a.1 a.2 e.1 e.2.1
  if e.2.2 then x.im else x.re

private def fromPivots (a : RowIndex × RowIndex) (e : SliceEntry) : ℤ :=
  ((decoder e).map fun (i,k) => k * coeffEntry a (selected i)).sum

private def witnessEntry (i : Fin 48) (e : SliceEntry) : ℤ :=
  ((witness i).map fun (a,k) => k * coeffEntry a e).sum

private def blocks : List BlockIndex :=
  [.inl ()] ++ ((List.finRange 7).map fun i => .inr (.inl i)) ++
    ((List.finRange 4).map fun i => .inr (.inr i))

private theorem mem_blocks (a : BlockIndex) : a ∈ blocks := by
  rcases a with ⟨⟩ | i | j <;> simp [blocks]

private def reconstructionCheck (a b : RowIndex) : Bool :=
  blocks.all fun r => blocks.all fun c =>
    (coeffEntry (a,b) (r,c,false) == fromPivots (a,b) (r,c,false)) &&
    (coeffEntry (a,b) (r,c,true) == fromPivots (a,b) (r,c,true))

private def rowNumber (a : RowIndex) : ℕ :=
  a.elim Fin.val (Sum.elim (fun i => i.val + 8) (fun _ => 16))

private theorem reconstructionCheck_swap (a b : RowIndex) :
    reconstructionCheck a b = reconstructionCheck b a := by
  have hc (e : SliceEntry) : coeffEntry (a,b) e = coeffEntry (b,a) e := by
    unfold coeffEntry coeffMatrix
    rw [add_comm]
  have hp (e : SliceEntry) : fromPivots (a,b) e = fromPivots (b,a) e := by
    simp only [fromPivots, hc]
  simp only [reconstructionCheck, hc, hp]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6000000 in
private theorem reconstructionCheck_ordered (a b : RowIndex) (hab : rowNumber a ≤ rowNumber b) :
    reconstructionCheck a b = true := by
  rcases a with i | i | ua <;> rcases b with j | j | ub
  all_goals (try cases ua) <;> (try cases ub)
  all_goals (try fin_cases i) <;> (try fin_cases j)
  all_goals norm_num [rowNumber] at hab
  all_goals decide +kernel

private theorem reconstructionCheck_true (a b : RowIndex) : reconstructionCheck a b = true := by
  rcases le_total (rowNumber a) (rowNumber b) with h | h
  · exact reconstructionCheck_ordered a b h
  · rw [reconstructionCheck_swap]
    exact reconstructionCheck_ordered b a h

private theorem reconstruction_cert (a b : RowIndex) (e : SliceEntry) :
    coeffEntry (a,b) e = fromPivots (a,b) e := by
  rcases e with ⟨r,c,im⟩
  have h := reconstructionCheck_true a b
  rw [reconstructionCheck, List.all_eq_true] at h
  have hr := h r (mem_blocks r)
  rw [List.all_eq_true] at hr
  have hc := hr c (mem_blocks c)
  rw [Bool.and_eq_true] at hc
  cases im
  · exact beq_iff_eq.mp hc.1
  · exact beq_iff_eq.mp hc.2

private def witnessesCheck (i : Fin 48) : Bool :=
  (List.finRange 48).all fun j =>
    witnessEntry i (selected j) == (if i = j then 8 else 0)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
private theorem witnessesCheck_true (i : Fin 48) : witnessesCheck i = true := by
  fin_cases i <;> decide +kernel

private theorem witnesses_cert (i j : Fin 48) :
    witnessEntry i (selected j) = if i = j then 8 else 0 := by
  have h := witnessesCheck_true i
  rw [witnessesCheck, List.all_eq_true] at h
  exact beq_iff_eq.mp (h j (List.mem_finRange j))

private def entry (e : SliceEntry) : NativeLiftMatrix →ₗ[ℝ] ℝ where
  toFun X := if e.2.2 then (X e.1 e.2.1).im else (X e.1 e.2.1).re
  map_add' X Y := by cases e.2.2 <;> simp
  map_smul' c X := by cases e.2.2 <;> simp

private theorem entry_coeff (a : RowIndex × RowIndex) (e : SliceEntry) :
    entry e (coeffMatrixC a.1 a.2) = (coeffEntry a e : ℝ) := by
  rcases e with ⟨r,c,h⟩
  let x := coeffMatrix a.1 a.2 r c
  cases h
  · change (GaussianInt.toComplex x).re = (x.re : ℝ)
    exact (GaussianInt.intCast_re x).symm
  · change (GaussianInt.toComplex x).im = (x.im : ℝ)
    exact (GaussianInt.intCast_im x).symm

private def reconstruct (e : SliceEntry) : NativeLiftMatrix →ₗ[ℝ] ℝ :=
  ((decoder e).map fun (i,k) => (k : ℝ) • entry (selected i)).sum

private theorem reconstruct_apply (e : SliceEntry) (X : NativeLiftMatrix) :
    reconstruct e X = ((decoder e).map fun (i,k) => (k : ℝ) * entry (selected i) X).sum := by
  unfold reconstruct
  induction decoder e with
  | nil => rfl
  | cons z zs ih => simp [ih]

private theorem reconstruct_coeff (e : SliceEntry) (a : RowIndex × RowIndex) :
    entry e (coeffMatrixC a.1 a.2) = reconstruct e (coeffMatrixC a.1 a.2) := by
  rw [reconstruct_apply, entry_coeff]
  simp only [entry_coeff]
  have h := congrArg (Int.cast : ℤ → ℝ) (reconstruction_cert a.1 a.2 e)
  rw [fromPivots] at h
  have hc (zs : List (Fin 48 × ℤ)) :
      (((zs.map fun (i,k) => k * coeffEntry a (selected i)).sum : ℤ) : ℝ) =
        (zs.map fun (i,k) => (k : ℝ) * (coeffEntry a (selected i) : ℝ)).sum := by
    induction zs with
    | nil => simp
    | cons x xs hx => simp [hx]
  exact h.trans (hc _)

set_option maxRecDepth 1500 in
private theorem reconstruct_raw (X : rawSlice) (e : SliceEntry) :
    entry e X.val = reconstruct e X.val := by
  have h : rawSlice ≤ LinearMap.ker (entry e - reconstruct e) := by
    rw [rawSlice_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have hzero : (entry e - reconstruct e) (coeffMatrixC a.1 a.2) = 0 := by
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact reconstruct_coeff e a
    exact LinearMap.mem_ker.mpr hzero
  have hx : X.val ∈ LinearMap.ker (entry e - reconstruct e) := h X.prop
  have hzero : (entry e - reconstruct e) X.val = 0 := LinearMap.mem_ker.mp hx
  rwa [LinearMap.sub_apply, sub_eq_zero] at hzero

private def readPivots : rawSlice →ₗ[ℝ] (Fin 48 → ℝ) :=
  LinearMap.pi fun i => (entry (selected i)).comp rawSlice.subtype

private def rawWitness (i : Fin 48) : NativeLiftMatrix :=
  ((witness i).map fun (a,k) => (k : ℝ) • coeffMatrixC a.1 a.2).sum

private theorem rawWitness_mem (i : Fin 48) : rawWitness i ∈ rawSlice := by
  unfold rawWitness
  induction witness i with
  | nil => exact rawSlice.zero_mem
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    apply rawSlice.add_mem _ ih
    apply rawSlice.smul_mem
    rw [rawSlice_eq]
    exact Submodule.subset_span ⟨z.1,rfl⟩

private theorem entry_rawWitness (i : Fin 48) (e : SliceEntry) :
    entry e (rawWitness i) = (witnessEntry i e : ℝ) := by
  unfold rawWitness witnessEntry
  induction witness i with
  | nil => simp
  | cons z zs ih => simp [entry_coeff, ih]

private theorem readPivots_injective : Function.Injective readPivots := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro X hX
  have hp (i : Fin 48) : entry (selected i) X.val = 0 :=
    congrFun (LinearMap.mem_ker.mp hX) i
  have hz (d : List (Fin 48 × ℤ)) : (d.map fun _ => (0 : ℝ)).sum = 0 := by
    induction d <;> simp_all
  have hzero (e : SliceEntry) : entry e X.val = 0 := by
    rw [reconstruct_raw X e, reconstruct_apply]
    simp only [hp, mul_zero]
    exact hz _
  apply Subtype.ext
  apply Matrix.ext
  intro r c
  exact Complex.ext (hzero (r,c,false)) (hzero (r,c,true))

private theorem readPivots_surjective : Function.Surjective readPivots := by
  intro y
  let X (i : Fin 48) : rawSlice := ⟨rawWitness i,rawWitness_mem i⟩
  refine ⟨∑ i, (y i / 8) • X i, ?_⟩
  have hv (i j : Fin 48) : readPivots (X i) j = if i = j then 8 else 0 := by
    change entry (selected j) (rawWitness i) = _
    rw [entry_rawWitness, witnesses_cert]
    by_cases hij : i = j <;> simp [hij]
  funext j
  rw [map_sum]
  simp [map_smul, Finset.sum_apply, hv, mul_ite]

/-- The span of the lifts of the rank-one elements `xx*` is 48-dimensional over the reals. -/
theorem twelveSlice_finrank : Module.finrank ℝ twelveSlice = 48 := by
  have hr : Module.finrank ℝ rawSlice = 48 := by
    rw [(LinearEquiv.ofBijective readPivots ⟨readPivots_injective,readPivots_surjective⟩).finrank_eq]
    simp
  have hm : rawSlice.map nativeReindex.toLinearMap = twelveSlice := by
    rw [rawSlice_eq, twelveSlice_span_coeffs, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hm, ← (nativeReindex.submoduleMap rawSlice).finrank_eq]
  exact hr

/-- The projection has a 21-dimensional real kernel by surjectivity. -/
theorem twelveProjection_ker_finrank : Module.finrank ℝ (LinearMap.ker twelveProjection) = 21 := by
  have h := LinearMap.finrank_range_add_finrank_ker twelveProjection
  rw [LinearMap.range_eq_top.mpr twelveProjection_surjective, finrank_top,
    FiniteMemory.Albert.native_dimension, twelveSlice_finrank] at h
  omega

end FiniteMemory.Lift
