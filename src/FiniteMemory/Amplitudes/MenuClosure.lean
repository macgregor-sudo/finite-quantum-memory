module

public import FiniteMemory.Amplitudes.UnitClosure

@[expose] public section
noncomputable section
namespace FiniteMemory.Amplitudes
open FiniteMemory.Tools Module Set Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "GL" => (End ℝ V)ˣ
local instance : TopologicalSpace GL := endUnitTopology
local instance : IsTopologicalGroup GL := isTopologicalGroup_induced (endUnitToContinuous (V := V))

theorem normalized_word_saturation {A : Type*} {p : WordLaw A} (L : LinearModel p V)
    (u : A → GL) (h : ∀ a, ∃ c : ℝ, 0 < c ∧ (u a).val = c • L.letter a)
    (hinv : ∀ a, (u a)⁻¹.val ∈ L.rescaledWords) :
    let R := Subgroup.closure (range u)
    ∀ X, X ∈ L.rescaledWords ↔ ∃ (c : ℝ) (g : GL), 0<c ∧ g ∈ R ∧ X = c • g.val := by
  let R := Subgroup.closure (range u)
  have hR : R ≤ L.rescaledWords.units := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨a,rfl⟩
    obtain ⟨c,hc,he⟩ := h a
    refine ⟨⟨c,[a],hc,?_⟩,hinv a⟩
    simpa [LinearModel.wordMap] using he
  have hw (w : List A) : ∃ (c : ℝ) (g : GL), 0<c ∧ g ∈ R ∧ L.wordMap w = c • g.val := by
    induction w with
    | nil => exact ⟨1,1,one_pos,R.one_mem,by simp [LinearModel.wordMap]⟩
    | cons a w ih =>
      obtain ⟨c,g,hc,hg,hword⟩ := ih
      obtain ⟨k,hk,ha⟩ := h a
      have he : L.letter a = k⁻¹ • (u a).val := by rw [ha,smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
      refine ⟨c*k⁻¹,g*u a,mul_pos hc (inv_pos.mpr hk),R.mul_mem hg (Subgroup.subset_closure ⟨a,rfl⟩),?_⟩
      change L.wordMap w * L.letter a = _
      rw [hword,he,smul_mul_assoc,mul_smul_comm,smul_smul,Units.val_mul]
  dsimp only
  intro X
  constructor
  · rintro ⟨c,w,hc,rfl⟩
    obtain ⟨k,g,hk,hg,he⟩ := hw w
    exact ⟨c*k,g,mul_pos hc hk,hg,by rw [he,smul_smul]⟩
  · rintro ⟨c,g,hc,hg,rfl⟩
    obtain ⟨k,w,hk,he⟩ := (hR hg).1
    change g.val = k • L.wordMap w at he
    exact ⟨c*k,w,mul_pos hc hk,by rw [he,smul_smul]⟩

theorem normalized_word_group_closure {A : Type*} {p : WordLaw A} (L : LinearModel p V)
    (u : A → GL) (h : ∀ a, ∃ c : ℝ, 0<c ∧ (u a).val = c • L.letter a)
    (hinv : ∀ a, (u a)⁻¹.val ∈ L.rescaledWords) (G : Subgroup GL) (hG : IsClosed (G : Set GL))
    (hdet : ∀ g ∈ G, LinearMap.det (g : End ℝ V) = 1) (hu : ∀ a, u a ∈ G) (hn : finrank ℝ V ≠ 0) :
    let R := Subgroup.closure (range u)
    {g : GL | g.val ∈ L.closedWordSemigroup ∧ g ∈ G} = (R.topologicalClosure : Set GL) ∧
    L.wordUnits ⊓ G = R.topologicalClosure := by
  let e := End.toContinuousLinearMap (𝕜 := ℝ) V
  let R := Subgroup.closure (range u)
  have hRG : R ≤ G := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    exact Set.range_subset_iff.mpr hu
  have hcg : R.topologicalClosure ≤ G := closure_minimal hRG hG
  have he : (L.rescaledWords.map e.toMonoidHom : Set (V →L[ℝ] V)) =
      {T | ∃ (c : ℝ) (r : GL), 0<c ∧ r ∈ R ∧ T = c • e r.val} := by
    ext T
    constructor
    · rintro ⟨X,hX,rfl⟩
      obtain ⟨c,r,hc,hr,rfl⟩ := (normalized_word_saturation L u h hinv X).mp hX
      exact ⟨c,r,hc,hr,map_smul e c _⟩
    · rintro ⟨c,r,hc,hr,rfl⟩
      exact ⟨c • r.val,(normalized_word_saturation L u h hinv _).mpr ⟨c,r,hc,hr,rfl⟩,map_smul e c _⟩
  have hiff (g : GL) (hg : g ∈ G) : g.val ∈ L.closedWordSemigroup ↔ g ∈ R.topologicalClosure := by
    change e g.val ∈ closure _ ↔ _
    rw [he]
    exact determinant_one_mem_closure_saturation R (fun r hr => hdet r (hRG hr)) hn g (hdet g hg)
  constructor
  · ext g
    exact ⟨fun h => (hiff _ h.2).mp h.1,fun h => ⟨(hiff _ (hcg h)).mpr h,hcg h⟩⟩
  · ext g
    constructor
    · intro hg
      exact (hiff _ hg.2).mp hg.1.1
    · intro hg
      have hi := R.topologicalClosure.inv_mem hg
      exact ⟨⟨(hiff _ (hcg hg)).mpr hg,(hiff _ (hcg hi)).mpr hi⟩,hcg hg⟩

end FiniteMemory.Amplitudes
