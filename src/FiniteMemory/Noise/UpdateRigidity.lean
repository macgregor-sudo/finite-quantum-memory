module

public import FiniteMemory.Noise.Readouts

/-! The Lüders maps of an unsharp frame test determine its unordered frame and its sharpness. -/
@[expose] public section
noncomputable section
namespace FiniteMemory.Noise
open FiniteMemory.Jordan
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : EuclideanJordanData E)

def lowAmplitude (η : ℝ) : ℝ := Real.sqrt ((1-η)/3)
def amplitudeDifference (η : ℝ) : ℝ := Real.sqrt ((1+2*η)/3) - lowAmplitude η

/-- The two spectral values of the positive square root on an atom and its complement. -/
def outcomeElement (η : ℝ) (p : E) : E :=
  lowAmplitude η • J.unit + amplitudeDifference η • p

def unreadChannel (F : J.Frame 3) (η : ℝ) : Module.End ℝ E :=
  ∑ i, J.product.quadraticRepresentation (outcomeElement J η (F.atom i))

def dephasing (F : J.Frame 3) : Module.End ℝ E :=
  ∑ i, J.product.quadraticRepresentation (F.atom i)

theorem quadratic_scalar_atom {p : E} (hp : J.IsIdempotent p) (b v : ℝ) (x : E) :
    J.product.quadraticRepresentation (b • J.unit + v • p) x =
      b^2 • x + (2*b*v) • J.product.product p x +
        v^2 • J.product.quadraticRepresentation p x := by
  have hpu : J.product.product p J.unit = p := by
    rw [J.product.commutative, J.product.unit_left]
  simp only [J.product.quadraticRepresentation_apply, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, J.product.unit_left, hpu, hp]
  module

private theorem amplitude_coefficients {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    3*(lowAmplitude η)^2 + 2*lowAmplitude η*amplitudeDifference η =
      1 - (amplitudeDifference η)^2 := by
  have hA := Real.sq_sqrt (show 0 ≤ (1+2*η)/3 by linarith)
  have hB := Real.sq_sqrt (show 0 ≤ (1-η)/3 by linarith)
  unfold amplitudeDifference lowAmplitude
  nlinarith only [hA,hB]

private theorem difference_pos {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    0 < amplitudeDifference η := by
  unfold amplitudeDifference lowAmplitude
  exact sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))

private theorem difference_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    amplitudeDifference s < amplitudeDifference t := by
  have hA := Real.sqrt_lt_sqrt (show 0 ≤ (1+2*s)/3 by linarith)
    (show (1+2*s)/3 < (1+2*t)/3 by linarith)
  have hB := Real.sqrt_le_sqrt (show (1-t)/3 ≤ (1-s)/3 by linarith)
  unfold amplitudeDifference lowAmplitude
  linarith

theorem unreadChannel_apply (F : J.Frame 3) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : E) :
    unreadChannel J F η x =
      (1 - (amplitudeDifference η)^2) • x + (amplitudeDifference η)^2 • dephasing J F x := by
  have hsum : ∑ i, J.product.product (F.atom i) x = x := by
    rw [← LinearMap.sum_apply, ← map_sum, F.sum_eq_unit, J.product.unit_left]
  simp only [unreadChannel, dephasing, LinearMap.sum_apply]
  simp_rw [outcomeElement, quadratic_scalar_atom J (F.isAtom _).1]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← amplitude_coefficients h0 h1]
  module

theorem dephasing_diagonal (F : J.Frame 3) (x : E) :
    dephasing J F x = F.diagonal (fun i => J.traceForm (F.atom i) x) := by
  simp only [dephasing, LinearMap.sum_apply, J.atom_compression (F.isAtom _),
    EuclideanJordanData.Frame.diagonal]

theorem dephasing_atom (F : J.Frame 3) (i : Fin 3) : dephasing J F (F.atom i) = F.atom i := by
  rw [dephasing_diagonal, EuclideanJordanData.Frame.diagonal,
    Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ i)).elim)]
  · simp [EuclideanJordanData.traceForm, (F.isAtom i).1, J.trace_atom (F.isAtom i)]
  · simp [EuclideanJordanData.traceForm, F.orthogonal j i hji]

private theorem diagonal_injective (F : J.Frame 3) : Function.Injective F.diagonal := by
  intro a b hab
  funext i
  have h := congrArg (fun z => J.trace (J.product.product z (F.atom i))) hab
  simpa only [F.mul_diagonal_atom, map_smul, smul_eq_mul, J.trace_atom (F.isAtom i), mul_one] using h

private theorem fixed_atom_mem_frame (F : J.Frame 3) {p : E} (hp : J.IsAtom p)
    (hfix : dephasing J F p = p) : p ∈ Set.range F.atom := by
  let a (i : Fin 3) := J.traceForm (F.atom i) p
  have h : F.diagonal a = p := (dephasing_diagonal J F p).symm.trans hfix
  have ht := F.trace_diagonal a
  rw [h, J.trace_atom hp, Fin.sum_univ_three] at ht
  have he : (fun i => a i ^ 2) = a := diagonal_injective J F (by rw [← F.diagonal_square, h, hp.1])
  have binary (i : Fin 3) : a i = 0 ∨ a i = 1 := by
    have hi := congrFun he i
    change a i ^ 2 = a i at hi
    exact mul_eq_zero.mp (show a i * (a i - 1) = 0 by nlinarith only [hi]) |>.imp id sub_eq_zero.mp
  rw [← h]
  unfold EuclideanJordanData.Frame.diagonal
  rw [Fin.sum_univ_three]
  rcases binary 0 with h₀|h₀ <;> rcases binary 1 with h₁|h₁ <;> rcases binary 2 with h₂|h₂ <;>
    simp only [h₀,h₁,h₂,zero_smul,one_smul,zero_add,add_zero] at ht ⊢
  all_goals first | exact ⟨_,rfl⟩ | norm_num at ht

theorem outcomeElement_positive_square {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    {p : E} (hp : J.IsAtom p) :
    outcomeElement J η p ∈ J.cone ∧
      J.product.product (outcomeElement J η p) (outcomeElement J η p) =
        η • p + ((1-η)/3) • J.unit := by
  have hu : J.unit ∈ J.cone := ⟨J.unit, (J.product.unit_left _).symm⟩
  have hs : p ∈ J.cone := ⟨p, hp.1.symm⟩
  constructor
  · exact J.product.add_mem_squareCone J.associative_inner _ _
      (J.product.nonnegative_smul_mem_squareCone _ hu _ (Real.sqrt_nonneg _))
      (J.product.nonnegative_smul_mem_squareCone _ hs _ (difference_pos h0 h1).le)
  · have hll : lowAmplitude η ^ 2 = (1-η)/3 := Real.sq_sqrt (by linarith)
    have hhh : (lowAmplitude η + amplitudeDifference η)^2 = (1+2*η)/3 := by
      unfold amplitudeDifference
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]
    have hc : 2 * lowAmplitude η * amplitudeDifference η + amplitudeDifference η ^ 2 = η := by
      nlinarith only [hll,hhh]
    have hpu : J.product.product p J.unit = p := by rw [J.product.commutative, J.product.unit_left]
    simp only [outcomeElement, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      J.product.unit_left, hpu, hp.1]
    calc
      _ = (2 * lowAmplitude η * amplitudeDifference η + amplitudeDifference η ^ 2) • p +
          lowAmplitude η ^ 2 • J.unit := by module
      _ = _ := by rw [hc,hll]

private theorem unread_atom (F : J.Frame 3) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (i : Fin 3) :
    unreadChannel J F η (F.atom i) = F.atom i := by
  rw [unreadChannel_apply J F h0.le h1.le, dephasing_atom]
  module

private theorem fixed_iff {F : J.Frame 3} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (x : E)
    (h : unreadChannel J F η x = x) : dephasing J F x = x := by
  have hz : (amplitudeDifference η)^2 • (dephasing J F x - x) = 0 := by
    calc
      _ = unreadChannel J F η x - x := by rw [unreadChannel_apply J F h0.le h1.le]; module
      _ = 0 := sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (difference_pos h0 h1).ne'))

private theorem frame_subset_of_unread_eq (F G : J.Frame 3) {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (heq : unreadChannel J F s = unreadChannel J G t) : Set.range F.atom ⊆ Set.range G.atom := by
  rintro _ ⟨i,rfl⟩
  apply fixed_atom_mem_frame J G (F.isAtom i)
  apply fixed_iff J ht ht'
  rw [← heq, unread_atom J F hs hs']

private theorem slot_trace_form (F : J.Frame 3) {i j : Fin 3} {z : E}
    (hz : z ∈ F.slot i j) (k : Fin 3) : J.traceForm (F.atom k) z = 0 := by
  have htr := F.trace_slot hz
  by_cases hi : k = i
  · subst k
    simp [EuclideanJordanData.traceForm,F.mul_atom_slot_left hz,htr]
  by_cases hj : k = j
  · subst k
    simp [EuclideanJordanData.traceForm,F.mul_atom_slot_right hz,htr]
  simp [EuclideanJordanData.traceForm,F.mul_atom_slot_other hz hi hj]

theorem unreadChannel_injective (hJ : J.IsSimple) (F G : J.Frame 3) {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (heq : unreadChannel J F s = unreadChannel J G t) : Set.range F.atom = Set.range G.atom ∧ s = t := by
  have hr := Set.Subset.antisymm (frame_subset_of_unread_eq J F G hs hs' ht ht' heq)
    (frame_subset_of_unread_eq J G F ht ht' hs hs' heq.symm)
  refine ⟨hr, ?_⟩
  obtain ⟨z,hz,hn⟩ := (F.slot 0 1).ne_bot_iff.mp (F.slot_nonzero hJ (by decide))
  have hf := slot_trace_form J F hz
  have hg (i : Fin 3) : J.traceForm (G.atom i) z = 0 := by
    obtain ⟨j, hj⟩ := (hr ▸ Set.mem_range_self i : G.atom i ∈ Set.range F.atom)
    rw [←hj,hf]
  have zf : dephasing J F z = 0 := by simp [dephasing_diagonal,EuclideanJordanData.Frame.diagonal,hf]
  have zg : dephasing J G z = 0 := by simp [dephasing_diagonal,EuclideanJordanData.Frame.diagonal,hg]
  have h := DFunLike.congr_fun heq z
  rw [unreadChannel_apply J F hs.le hs'.le, unreadChannel_apply J G ht.le ht'.le, zf,zg,
    smul_zero,smul_zero,add_zero,add_zero] at h
  have hh : ((1-amplitudeDifference s^2)-(1-amplitudeDifference t^2)) • z = 0 := by
    rw [sub_smul, h, sub_self]
  have hcoeff := (smul_eq_zero.mp hh).resolve_right hn
  have hsum := add_pos (difference_pos hs hs') (difference_pos ht ht')
  apply le_antisymm <;> apply le_of_not_gt <;> intro hgt
  · have hlt := difference_lt ht.le hgt
    nlinarith only [mul_pos (sub_pos.mpr hlt) hsum,hcoeff]
  · have hlt := difference_lt hs.le hgt
    nlinarith only [mul_pos (sub_pos.mpr hlt) hsum,hcoeff]

/-- Full three-index obstruction, including joint maps of arbitrary sign. -/
theorem no_joint_update (hJ : J.IsSimple) (P Q R : J.Frame 3) {s t u : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (different : Set.range P.atom ≠ Set.range Q.atom ∨ s ≠ t) :
    ¬ ∃ T : Fin 3 → Fin 3 → Fin 3 → Module.End ℝ E,
      (∀ i, ∑ j, ∑ k, T i j k = J.product.quadraticRepresentation (outcomeElement J s (P.atom i))) ∧
      (∀ j, ∑ i, ∑ k, T i j k = J.product.quadraticRepresentation (outcomeElement J t (Q.atom j))) ∧
      (∀ k, ∑ i, ∑ j, T i j k = J.product.quadraticRepresentation (outcomeElement J u (R.atom k))) := by
  rintro ⟨T,hP,hQ,_⟩
  have hu : unreadChannel J P s = unreadChannel J Q t := by
    simp only [unreadChannel, ← hP, ← hQ]
    exact Finset.sum_comm
  have H := unreadChannel_injective J hJ P Q hs hs' ht ht' hu
  exact different.elim (fun hn => hn H.1) (fun hn => hn H.2)

end FiniteMemory.Noise
