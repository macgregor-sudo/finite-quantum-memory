module

public import FiniteMemory.Jordan.ConeNormalization

/-! The Jordan product is determined by the cone of squares and the order unit.
The midpoint-extreme points of the unit interval are exactly the idempotents. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

local notation "L" => J.product.product

def unitInterval : Set E := {x | x ∈ J.cone ∧ J.unit - x ∈ J.cone}

def IsExtremeUnitInterval (x : E) : Prop :=
  x ∈ J.unitInterval ∧ ∀ a ∈ J.unitInterval, ∀ b ∈ J.unitInterval,
    a + b = (2 : ℝ) • x → a = b

theorem product_complement {c : E} (hc : J.IsIdempotent c) : L c (J.unit - c) = 0 := by
  rw [map_sub, J.product.commutative c J.unit, J.product.unit_left, hc, sub_self]

theorem idempotent_complement {c : E} (hc : J.IsIdempotent c) : J.IsIdempotent (J.unit - c) := by
  change L (J.unit - c) (J.unit - c) = _
  rw [map_sub, J.product.commutative (J.unit - c) J.unit, J.product.unit_left,
    J.product.commutative (J.unit - c) c, J.product_complement hc, sub_zero]

private theorem trace_pair_zero_of_positive_sum {p a b x : E} (hp : J.IsIdempotent p)
    (ha : a ∈ J.cone) (hb : b ∈ J.cone) (h : a + b = (2 : ℝ) • x)
    (hpx : J.traceForm p x = 0) : J.traceForm p a = 0 := by
  have hsum := congrArg (J.traceBilinForm p) h
  simp only [map_add, map_smul, smul_eq_mul, traceBilinForm_apply, hpx, mul_zero] at hsum
  linarith [J.traceForm_idempotent_cone_nonnegative hp ha,
    J.traceForm_idempotent_cone_nonnegative hp hb]

theorem idempotent_isExtremeUnitInterval {c : E} (hc : J.IsIdempotent c) :
    J.IsExtremeUnitInterval c := by
  have hcc := J.idempotent_complement hc
  refine ⟨⟨⟨c, hc.symm⟩, ⟨J.unit - c, hcc.symm⟩⟩, ?_⟩
  intro a ha b hb hab
  have horth : J.traceForm c (J.unit - c) = 0 := by
    rw [traceForm, J.product_complement hc, map_zero]
  have horth' : J.traceForm (J.unit - c) c = 0 := (J.traceForm_comm _ _).trans horth
  have hpa := trace_pair_zero_of_positive_sum J hcc ha.1 hb.1 hab horth'
  have hLa := J.cone_zero_pairing_support hcc ha.1 hpa
  rw [map_sub, LinearMap.sub_apply, J.product.unit_left, sub_eq_zero] at hLa
  have hab' : (J.unit - a) + (J.unit - b) = (2 : ℝ) • (J.unit - c) := by
    linear_combination (norm := module) -hab
  have hqa := trace_pair_zero_of_positive_sum J hc ha.2 hb.2 hab' horth
  have hLca := J.cone_zero_pairing_support hc ha.2 hqa
  rw [map_sub, J.product.commutative c J.unit, J.product.unit_left, sub_eq_zero] at hLca
  have hac := hLa.trans hLca.symm
  rw [hac] at hab ⊢
  linear_combination (norm := module) -hab

theorem Frame.diagonal_complement {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ) :
    J.unit - F.diagonal a = F.diagonal (fun i => 1 - a i) := by
  rw [← F.diagonal_one]
  simp only [Frame.diagonal, sub_smul, Finset.sum_sub_distrib]

theorem Frame.diagonal_mem_unitInterval {n : ℕ} (F : J.Frame n) (a : Fin n → ℝ) :
    F.diagonal a ∈ J.unitInterval ↔ ∀ i, 0 ≤ a i ∧ a i ≤ 1 := by
  change (F.diagonal a ∈ J.cone ∧ J.unit - F.diagonal a ∈ J.cone) ↔ _
  rw [Frame.diagonal_complement _ F a, Frame.diagonal_mem_cone_iff, Frame.diagonal_mem_cone_iff]
  simp only [sub_nonneg, forall_and]

theorem isIdempotent_of_extremeUnitInterval {x : E} (hx : J.IsExtremeUnitInterval x) :
    J.IsIdempotent x := by
  classical
  obtain ⟨n, F, a, ha⟩ := J.spectral_resolution x
  change x = F.diagonal a at ha
  have hc := (Frame.diagonal_mem_unitInterval J F a).mp (ha ▸ hx.1)
  have h01 (i : Fin n) : a i = 0 ∨ a i = 1 := by
    by_contra! hi
    let d := min (a i) (1 - a i) / 2
    have hd : 0 < d := half_pos (lt_min ((hc i).1.lt_of_ne hi.1.symm)
      (sub_pos.mpr ((hc i).2.lt_of_ne hi.2)))
    have hdmin : d ≤ min (a i) (1 - a i) :=
      half_le_self (le_min (hc i).1 (sub_nonneg.mpr (hc i).2))
    have hd₀ : d ≤ a i := le_trans hdmin (min_le_left _ _)
    have hd₁ : d ≤ 1 - a i := le_trans hdmin (min_le_right _ _)
    let p (j : Fin n) := a j + if j = i then d else 0
    let m (j : Fin n) := a j - if j = i then d else 0
    have hp : F.diagonal p ∈ J.unitInterval := (Frame.diagonal_mem_unitInterval J F p).mpr fun j => by
      by_cases hji : j = i
      · subst j
        simp only [p, ite_true]
        constructor <;> linarith [(hc i).1, (hc i).2]
      · simpa only [p, hji, ite_false, add_zero] using hc j
    have hm : F.diagonal m ∈ J.unitInterval := (Frame.diagonal_mem_unitInterval J F m).mpr fun j => by
      by_cases hji : j = i
      · subst j
        simp only [m, ite_true]
        constructor <;> linarith [(hc i).1, (hc i).2]
      · simpa only [m, hji, ite_false, sub_zero] using hc j
    have hpms : F.diagonal p + F.diagonal m = (2 : ℝ) • x := by
      rw [ha]
      simp only [Frame.diagonal, ← Finset.sum_add_distrib, Finset.smul_sum, ← add_smul,
        smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      dsimp [p, m]
      ring
    have h := congrArg (J.traceForm (F.atom i)) (hx.2 _ hp _ hm hpms)
    simp only [Frame.traceForm_atom_diagonal, p, m, ite_true] at h
    linarith
  rw [ha]
  change L (F.diagonal a) (F.diagonal a) = F.diagonal a
  rw [F.diagonal_square]
  congr 1
  funext i
  rcases h01 i with hi | hi <;> simp [hi]

theorem idempotent_iff_extremeUnitInterval (x : E) :
    J.IsIdempotent x ↔ J.IsExtremeUnitInterval x :=
  ⟨J.idempotent_isExtremeUnitInterval, J.isIdempotent_of_extremeUnitInterval⟩

theorem mem_unitInterval_iff_of_coneAutomorphism {g : (End ℝ E)ˣ}
    (hg : g ∈ J.openConeAutomorphisms) (he : g.val J.unit = J.unit) (x : E) :
    g.val x ∈ J.unitInterval ↔ x ∈ J.unitInterval := by
  have h := J.mem_openConeAutomorphisms_iff_cone.mp hg
  have hcomplement : J.unit - g.val x = g.val (J.unit - x) := by rw [map_sub, he]
  change (g.val x ∈ J.cone ∧ J.unit - g.val x ∈ J.cone) ↔ _
  rw [hcomplement, h, h]
  rfl

theorem preserves_idempotent_of_coneAutomorphism {g : (End ℝ E)ˣ} (hg : g ∈ J.openConeAutomorphisms)
    (he : g.val J.unit = J.unit) {c : E} (hc : J.IsIdempotent c) : J.IsIdempotent (g.val c) := by
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv g
  change J.IsIdempotent (f c)
  have hf (x : E) : f x ∈ J.unitInterval ↔ x ∈ J.unitInterval :=
    J.mem_unitInterval_iff_of_coneAutomorphism hg he x
  have h := J.idempotent_isExtremeUnitInterval hc
  apply J.isIdempotent_of_extremeUnitInterval
  refine ⟨(hf c).mpr h.1, ?_⟩
  intro a ha b hb hab
  have ha' : f.symm a ∈ J.unitInterval := (hf _).mp (by simpa only [f.apply_symm_apply] using ha)
  have hb' : f.symm b ∈ J.unitInterval := (hf _).mp (by simpa only [f.apply_symm_apply] using hb)
  have hs : f.symm a + f.symm b = (2 : ℝ) • c := by
    apply f.injective
    simpa only [map_add, map_smul, f.apply_symm_apply] using hab
  exact f.symm.injective (h.2 _ ha' _ hb' hs)

theorem idempotent_sum_iff_orthogonal {c d : E} (hc : J.IsIdempotent c) (hd : J.IsIdempotent d) :
    J.IsIdempotent (c + d) ↔ L c d = 0 := by
  change L (c + d) (c + d) = c + d ↔ _
  simp only [map_add, LinearMap.add_apply, hc, hd, J.product.commutative d c]
  constructor
  · intro h
    linear_combination (norm := module) (1 / 2 : ℝ) • h
  · intro h
    simp [h]

theorem preserves_product_of_coneOrderIso {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (J' : EuclideanJordanData E') (f : E ≃ₗ[ℝ] E')
    (hf : ∀ x, f x ∈ J'.cone ↔ x ∈ J.cone) (he : f J.unit = J'.unit) (x y : E) :
    f (L x y) = J'.product.product (f x) (f y) := by
  have hinterval (x : E) : f x ∈ J'.unitInterval ↔ x ∈ J.unitInterval := by
    have hcomplement : J'.unit - f x = f (J.unit - x) := by rw [map_sub, he]
    change (f x ∈ J'.cone ∧ J'.unit - f x ∈ J'.cone) ↔ (x ∈ J.cone ∧ J.unit - x ∈ J.cone)
    rw [hcomplement, hf, hf]
  have hidem {c : E} (hc : J.IsIdempotent c) : J'.IsIdempotent (f c) := by
    have h := J.idempotent_isExtremeUnitInterval hc
    apply J'.isIdempotent_of_extremeUnitInterval
    refine ⟨(hinterval c).mpr h.1, ?_⟩
    intro a ha b hb hab
    have ha' : f.symm a ∈ J.unitInterval := (hinterval _).mp (by simpa only [f.apply_symm_apply] using ha)
    have hb' : f.symm b ∈ J.unitInterval := (hinterval _).mp (by simpa only [f.apply_symm_apply] using hb)
    have hs : f.symm a + f.symm b = (2 : ℝ) • c := by
      apply f.injective
      simpa only [map_add, map_smul, f.apply_symm_apply] using hab
    exact f.symm.injective (h.2 _ ha' _ hb' hs)
  have hsq (w : E) : f (L w w) = J'.product.product (f w) (f w) := by
    obtain ⟨n, F, a, hw⟩ := J.spectral_resolution w
    have hi (i : Fin n) : J'.IsIdempotent (f (F.atom i)) := hidem (F.isAtom i).1
    have horth (i j : Fin n) (hij : i ≠ j) :
        J'.product.product (f (F.atom i)) (f (F.atom j)) = 0 := by
      have hsum := (J.idempotent_sum_iff_orthogonal (F.isAtom i).1 (F.isAtom j).1).mpr
        (F.orthogonal i j hij)
      have hgs := hidem hsum
      rw [map_add] at hgs
      exact (J'.idempotent_sum_iff_orthogonal (hi i) (hi j)).mp hgs
    rw [hw, J.product.square_of_orthogonal_expansion _ _ (fun i => (F.isAtom i).1) F.orthogonal,
      map_sum, map_sum]
    simp only [map_smul]
    rw [J'.product.square_of_orthogonal_expansion (fun i => f (F.atom i)) a hi horth]
  have h := hsq (x + y)
  simp only [map_add, LinearMap.add_apply, hsq, J.product.commutative y x,
    J'.product.commutative (f y) (f x)] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • h

theorem preserves_product_of_coneAutomorphism {g : (End ℝ E)ˣ} (hg : g ∈ J.openConeAutomorphisms)
    (he : g.val J.unit = J.unit) (x y : E) : g.val (L x y) = L (g.val x) (g.val y) :=
  J.preserves_product_of_coneOrderIso J (LinearMap.GeneralLinearGroup.toLinearEquiv g)
    (J.mem_openConeAutomorphisms_iff_cone.mp hg) he x y

end FiniteMemory.Jordan.EuclideanJordanData
