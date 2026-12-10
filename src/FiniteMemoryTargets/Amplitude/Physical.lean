module

public import FiniteMemoryTargets.Amplitude.Block
public import FiniteMemoryTargets.WordCoordinates
public import FiniteMemory.Chains.Defs
public import FiniteMemory.Corner.Compression

@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open FiniteMemory FiniteMemory.Chains Matrix Module Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

variable {A : Type*} {d m : ℕ}

def krausMap (D : List (Mat d)) : MatrixMap d := (RectCPMap.ofKraus D).map.toContinuousLinearMap

theorem reached_word (K : A → List (Mat d)) (T : A → MatrixMap d)
    (h : ∀ a x, T a x = applyK (K a) x) (w : List A) (x : Mat d) :
    reached K x w = wordMap T w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change reached K (applyK (K a) x) w = wordMap T w (T a x)
    rw [h,ih]

theorem applyK_compress (V : Rect d m) (D : List (Mat d)) (x : Mat m) :
    applyK (D.map (fun k => Vᴴ*k*V)) x = Vᴴ * applyK D (V*x*Vᴴ) * V := by
  induction D with
  | nil => simp [applyK]
  | cons k D ih =>
    simp only [List.map_cons,applyK,List.map_map,List.sum_cons] at ih ⊢
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Function.comp_apply,Matrix.mul_assoc] at ih ⊢
    rw [ih]

def physicalRealization {p : WordLaw A} (x : Mat d) (K : A → List (Mat d)) (hx : x.PosSemidef)
    (ht : x.trace=1) (he : deviceLaw K x = p) : CPRealization p d where
  start := x
  start_psd := hx
  start_trace := congrArg Complex.re ht
  letter a := krausMap (K a)
  letter_cp a := AlbertSequential.krausAction_completelyPositive (K a)
  realizes w := by
    rw [← reached_word K _ (fun _ _ => rfl)]
    exact congrFun he w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} {p : WordLaw A} (L : LinearModel p E) (b : Basis (Fin N) ℝ E)
    {D : QuotientDatum m E} (S : IntertwiningSemigroup D)
    (T : A → MatrixMap m) (K : A → List (Mat m))
    (hT : ∀ a x, T a x = applyK (K a) x)

def publicFiber (M : Model A N) (K : A → List (Mat m)) : Set (Op m) :=
  {T | (T, (1 : EndR N)) ∈ closure {z : Op m × EndR N | ∃ (c : ℝ) (w : List A),
    0 < c ∧ z.2 = c • wordMatrix M w ∧ ∀ x, z.1 x = (c : ℂ) • reached K x w}}

include hT

theorem fiber_coordinate (hS : S.members = (rescaledJointWords T L).topologicalClosure) (v : Op m) :
    v ∈ S.fiber ↔ v ∈ publicFiber (modelCoordinates L b) K := by
  let e := (continuousEndCoordinates b).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph
  let H := (Homeomorph.refl (Op m)).prodCongr e
  let R := (rescaledJointWords T L : Set (MatrixMap m × (E →L[ℝ] E)))
  have him : H '' R = {z : Op m × EndR N | ∃ (c : ℝ) (w : List A),
      0<c ∧ z.2=c • wordMatrix (modelCoordinates L b) w ∧ ∀ x,z.1 x=(c:ℂ) • reached K x w} := by
    ext z
    constructor
    · rintro ⟨_,⟨c,w,hc,rfl⟩,rfl⟩
      refine ⟨c,w,hc,?_,fun x => ?_⟩
      · change continuousEndCoordinates b (c • continuousEnd (L.wordMap w)) = _
        rw [map_smul,modelCoordinates_word]
        rfl
      · rw [reached_word K T hT]
        rfl
    · rintro ⟨c,w,hc,hz,hh⟩
      refine ⟨_,⟨c,w,hc,rfl⟩,Prod.ext ?_ ?_⟩
      · apply ContinuousLinearMap.ext
        intro x
        change (c:ℂ) • wordMap T w x = z.1 x
        rw [← reached_word K T hT]
        exact (hh x).symm
      · change continuousEndCoordinates b (c • continuousEnd (L.wordMap w)) = z.2
        rw [hz,map_smul,modelCoordinates_word]
        rfl
  change (v,1) ∈ S.members ↔ _
  rw [hS]
  change (v,1) ∈ closure R ↔ (v,1) ∈ closure _
  rw [← him,← H.image_closure]
  have h1 : H (v,1) = (v,1) := Prod.ext rfl (map_one (continuousEndCoordinates b))
  rw [← h1]
  exact H.injective.mem_set_image.symm

theorem leastCorner_coordinate (hS : S.members = (rescaledJointWords T L).topologicalClosure) (v : Op m) :
    leastCorner (modelCoordinates L b) K v ↔ v ∈ S.fiber ∧ v*v=v ∧
      ∀ y ∈ S.fiber, endomorphismRank v ≤ endomorphismRank y := by
  have he := fiber_coordinate L b S T K hT hS
  constructor
  · rintro ⟨hf,hu,_,hr⟩
    exact ⟨(he v).mpr hf,hu,fun y hy => hr y ((he y).mp hy)⟩
  · rintro ⟨hf,hu,hr⟩
    exact ⟨(he v).mp hf,hu,(S.cp (g := 1) hf).exists_kraus,fun y hy => hr y ((he y).mpr hy)⟩

end FiniteMemoryTargets
