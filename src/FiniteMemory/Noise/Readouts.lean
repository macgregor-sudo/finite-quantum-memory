module

public import FiniteMemory.Jordan.Peirce

/-! A joint readout for any three rank-three Jordan frames. -/
@[expose] public section
noncomputable section
namespace FiniteMemory.Noise
open FiniteMemory.Jordan
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (J : EuclideanJordanData E)

/-- The positive parent effect of a triple of tested atoms. -/
def parentEffect (p q r : E) : E :=
  let z := p + q + r - (1/3 : ℝ) • J.unit
  (1/30 : ℝ) • J.product.product z z

theorem parentEffect_mem (p q r : E) : parentEffect J p q r ∈ J.cone :=
  J.product.nonnegative_smul_mem_squareCone _ ⟨_, rfl⟩ _ (by norm_num)

private theorem unit_right (x : E) : J.product.product x J.unit = x := by
  rw [J.product.commutative, J.product.unit_left]

private theorem square_add (x y : E) :
    J.product.product (x+y) (x+y) =
      J.product.product x x + (2:ℝ) • J.product.product x y + J.product.product y y := by
  simp only [map_add, LinearMap.add_apply, J.product.commutative y x]
  module

private theorem sum_square_translate (F : J.Frame 3) (x : E) :
    (∑ i, J.product.product (x + F.atom i) (x + F.atom i)) =
      (3:ℝ) • J.product.product x x + (2:ℝ) • x + J.unit := by
  simp_rw [square_add, (F.isAtom _).1]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.smul_sum, ← map_sum, F.sum_eq_unit, unit_right]
  module

private theorem sum_square_pair (F G : J.Frame 3) (x : E) :
    (∑ i, ∑ j, J.product.product (x + F.atom i + G.atom j) (x + F.atom i + G.atom j)) =
      (9:ℝ) • J.product.product x x + (12:ℝ) • x + (8:ℝ) • J.unit := by
  simp_rw [sum_square_translate J G]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, sum_square_translate,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, F.sum_eq_unit]
  module

theorem parentEffect_marginal {p : E} (hp : J.IsAtom p) (F G : J.Frame 3) :
    (∑ i, ∑ j, parentEffect J p (F.atom i) (G.atom j)) =
      (1/2 : ℝ) • p + (1/6 : ℝ) • J.unit := by
  let x := p - (1/3 : ℝ) • J.unit
  have reorder (q r : E) : p + q + r - (1/3 : ℝ) • J.unit = x + q + r := by
    dsimp [x]
    abel
  have hx : J.product.product x x = (1/3 : ℝ) • p + (1/9 : ℝ) • J.unit := by
    simp only [x, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      hp.1, J.product.unit_left, unit_right]
    module
  simp only [parentEffect, reorder, ← Finset.smul_sum, sum_square_pair, hx]
  dsimp [x]
  module

private theorem parent_swap_first (p q r : E) :
    parentEffect J p q r = parentEffect J q p r := by
  unfold parentEffect
  rw [add_comm p q]

private theorem parent_cycle (p q r : E) :
    parentEffect J p q r = parentEffect J r p q := by
  unfold parentEffect
  rw [show p + q + r = r + p + q by abel]

/-- Positivity, total mass and all three marginals of the same joint readout. -/
structure JointReadout (P Q R : J.Frame 3) (η : ℝ) (H : Fin 3 → Fin 3 → Fin 3 → E) : Prop where
  positive : ∀ i j k, H i j k ∈ J.cone
  total : ∑ i, ∑ j, ∑ k, H i j k = J.unit
  first : ∀ i, ∑ j, ∑ k, H i j k = η • P.atom i + ((1-η)/3) • J.unit
  second : ∀ j, ∑ i, ∑ k, H i j k = η • Q.atom j + ((1-η)/3) • J.unit
  third : ∀ k, ∑ i, ∑ j, H i j k = η • R.atom k + ((1-η)/3) • J.unit

/-- Mixing the joint effects with the uniform joint measurement gives a joint readout for every
sharpness in [0, 1/2]. -/
def noisyParent (η : ℝ) (p q r : E) : E :=
  (2*η) • parentEffect J p q r + ((1-2*η)/27) • J.unit

private theorem noisy_marginal (η : ℝ) {p : E} (hp : J.IsAtom p) (F G : J.Frame 3) :
    (∑ j, ∑ k, noisyParent J η p (F.atom j) (G.atom k)) =
      η • p + ((1-η)/3) • J.unit := by
  simp only [noisyParent, Finset.sum_add_distrib, ← Finset.smul_sum, parentEffect_marginal J hp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

theorem noisy_joint_readout (P Q R : J.Frame 3) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1/2) :
    JointReadout J P Q R η (fun i j k => noisyParent J η (P.atom i) (Q.atom j) (R.atom k)) := by
  have hpos : J.unit ∈ J.cone := ⟨J.unit, (J.product.unit_left _).symm⟩
  refine ⟨fun i j k => ?_, ?_, fun i => noisy_marginal J _ (P.isAtom i) Q R, ?_, ?_⟩
  · apply J.product.add_mem_squareCone J.associative_inner _ _
    · exact J.product.nonnegative_smul_mem_squareCone _ (parentEffect_mem ..) _ (by positivity)
    · exact J.product.nonnegative_smul_mem_squareCone _ hpos _ (by linarith)
  · simp only [noisy_marginal J _ (P.isAtom _), Finset.sum_add_distrib, ← Finset.smul_sum,
      P.sum_eq_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  · intro j
    simpa only [noisyParent, parent_swap_first J (Q.atom j)] using
      noisy_marginal J η (Q.isAtom j) P R
  · intro k
    simp_rw [noisyParent, parent_cycle J (P.atom _) (Q.atom _) (R.atom k)]
    exact noisy_marginal J η (R.isAtom k) P Q

theorem parent_joint_readout (P Q R : J.Frame 3) :
    JointReadout J P Q R (1/2) (fun i j k => parentEffect J (P.atom i) (Q.atom j) (R.atom k)) := by
  simpa [noisyParent] using noisy_joint_readout J P Q R
    (show 0 ≤ (1/2:ℝ) by norm_num) (le_refl _)

end FiniteMemory.Noise
