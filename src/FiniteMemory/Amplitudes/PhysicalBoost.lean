module

public import FiniteMemory.Amplitudes.OddWitt
public import FiniteMemory.Amplitudes.LorentzBoost

@[expose] public section
namespace FiniteMemory.Amplitudes
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem markedBoost_mulVec (j : ι) (v : (ι ⊕ ι) → ℂ) :
    (markedBoost j).mulVec v =
      Sum.elim (Pi.single j (v (.inr j))) (Pi.single j (v (.inl j))) := by
  funext i
  cases i <;> simp [markedBoost,Matrix.mulVec, dotProduct,Fintype.sum_sum_type,
    Matrix.diagonal_apply,Pi.single_apply] <;> split_ifs <;> simp_all

theorem oddBoost_mulVec (j : ι) (v : (Unit ⊕ ι ⊕ ι) → ℂ) :
    (oddBoost j).mulVec v = Sum.elim (fun _ => 0) ((markedBoost j).mulVec (v ∘ Sum.inr)) := by
  funext i
  cases i <;> simp [oddBoost,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_def]

end
end FiniteMemory.Amplitudes

namespace AlbertSequential.SpinFactorCoordinates
open FiniteMemory.Amplitudes FiniteMemory.Jordan
open scoped InnerProductSpace
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : EuclideanJordanData E}
  (S : SpinFactorCoordinates J.product W) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : OrthonormalBasis κ ℝ W)

/-- Native spin-factor coordinates in an arbitrary real orthonormal spatial basis. -/
def physicalCoordinates (x : E) : (Unit ⊕ κ) → ℂ :=
  Sum.elim (fun _ => ((S.coordinates x).1 : ℂ))
    (fun i => (⟪b i,(S.coordinates x).2⟫_ℝ : ℂ))

omit [DecidableEq κ] in
theorem physicalCoordinates_injective : Function.Injective (S.physicalCoordinates b) := by
  intro x y h
  apply S.coordinates.injective
  apply Prod.ext
  · exact Complex.ofReal_injective (congrFun h (.inl ()))
  · apply b.repr.injective
    ext i
    apply Complex.ofReal_injective
    simpa only [OrthonormalBasis.repr_apply_apply,physicalCoordinates,Sum.elim_inr] using congrFun h (.inr i)

theorem physicalCoordinates_boost (k : κ) (x : E) :
    S.physicalCoordinates b (S.nativeBoost (b k) x) =
      Sum.elim (fun _ => S.physicalCoordinates b x (.inr k))
        (Pi.single k (S.physicalCoordinates b x (.inl ()))) := by
  funext i
  cases i with
  | inl i => simp [physicalCoordinates,S.nativeBoost_apply]
  | inr i =>
    simp [physicalCoordinates,S.nativeBoost_apply,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal,Pi.single_apply]
    split_ifs <;> rfl

theorem physicalCoordinates_markedBoost {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι) (k : κ) (q : (ι ⊕ ι) ≃ (Unit ⊕ κ))
    (ht : q (.inl j) = .inl ()) (hs : q (.inr j) = .inr k) (x : E) :
    (S.physicalCoordinates b (S.nativeBoost (b k) x)) ∘ q =
      (markedBoost j).mulVec ((S.physicalCoordinates b x) ∘ q) := by
  rw [S.physicalCoordinates_boost,markedBoost_mulVec]
  funext i
  cases i with
  | inl i =>
    by_cases hi : i = j
    · subst i; simp [ht,hs]
    · have h₁ : q (.inl i) ≠ .inl () := fun e => hi (Sum.inl.inj (q.injective (e.trans ht.symm)))
      have h₂ : q (.inl i) ≠ .inr k := fun e => by cases q.injective (e.trans hs.symm)
      cases h : q (.inl i) <;> simp_all
  | inr i =>
    by_cases hi : i = j
    · subst i; simp [ht,hs]
    · have h₁ : q (.inr i) ≠ .inl () := fun e => by cases q.injective (e.trans ht.symm)
      have h₂ : q (.inr i) ≠ .inr k := fun e => hi (Sum.inr.inj (q.injective (e.trans hs.symm)))
      cases h : q (.inr i) <;> simp_all

theorem physicalCoordinates_oddBoost {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι) (k : κ) (q : (Unit ⊕ ι ⊕ ι) ≃ (Unit ⊕ κ))
    (ht : q (.inr (.inl j)) = .inl ()) (hs : q (.inr (.inr j)) = .inr k) (x : E) :
    (S.physicalCoordinates b (S.nativeBoost (b k) x)) ∘ q =
      (oddBoost j).mulVec ((S.physicalCoordinates b x) ∘ q) := by
  rw [S.physicalCoordinates_boost,oddBoost_mulVec,markedBoost_mulVec]
  funext idx
  have hzero (i : Unit ⊕ ι ⊕ ι) (hp : i ≠ .inr (.inl j)) (hm : i ≠ .inr (.inr j)) :
      (Sum.elim (fun _ : Unit => S.physicalCoordinates b x (.inr k))
        (Pi.single k (S.physicalCoordinates b x (.inl ())))) (q i) = 0 := by
    have h₁ : q i ≠ .inl () := fun e => hp (q.injective (e.trans ht.symm))
    have h₂ : q i ≠ .inr k := fun e => hm (q.injective (e.trans hs.symm))
    cases h : q i <;> simp_all
  cases idx with
  | inl i => exact hzero _ (by simp) (by simp)
  | inr idx =>
    cases idx with
    | inl i =>
      by_cases hi : i = j
      · subst i; simp [ht,hs,Function.comp_def]
      · simpa [hi] using hzero (.inr (.inl i)) (by simpa) (by simp)
    | inr i =>
      by_cases hi : i = j
      · subst i; simp [ht,hs,Function.comp_def]
      · simpa [hi] using hzero (.inr (.inr i)) (by simp) (by simpa)

end
end AlbertSequential.SpinFactorCoordinates

namespace FiniteMemory.Amplitudes
/-- A finite coordinate identification can simultaneously mark the time axis
and a chosen spatial axis. -/
theorem exists_two_marked_equiv {I K : Type*} [Fintype I] [Fintype K] (hc : Fintype.card I = Fintype.card K)
    (a b : I) (x y : K) (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ q : I ≃ K, q a = x ∧ q b = y := by
  classical
  let p := Fintype.equivOfCardEq hc
  let e := p.trans (Equiv.swap (p a) x)
  have h : e a = x := by simp [e]
  have hb : x ≠ e b := by simpa [← h] using (e.injective.ne hab)
  exact ⟨e.trans (Equiv.swap (e b) y),by simp [h,Equiv.swap_apply_of_ne_of_ne hb hxy],by simp⟩

end FiniteMemory.Amplitudes
