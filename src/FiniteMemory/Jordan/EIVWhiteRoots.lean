module

public import FiniteMemory.Jordan.RestrictedRootSpaces

/-! Positive generation determines both nonzero simple restrictions in the
Albert restricted root system, up to interchanging the endpoints. -/

@[expose] public section
namespace FiniteMemory.Jordan.Native

local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2
local notation "η" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 2

theorem two_positive_generators_at_separator (a : SplitDiagonal 3) (ha : StrictAnti a.val)
    {u v : SplitDiagonal 3 →ₗ[ℝ] ℝ}
    (hu : u ∈ positiveRestrictedRoots a) (hv : v ∈ positiveRestrictedRoots a)
    (hα : ∃ m n : ℕ, m • u separatingDiagonal + n • v separatingDiagonal = 2)
    (hγ : ∃ m n : ℕ, m • u separatingDiagonal + n • v separatingDiagonal = 5) :
    (u = α ∧ v = γ) ∨ (u = γ ∧ v = α) := by
  rw [positiveRestrictedRoots_eq a ha] at hu hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  obtain ⟨m, n, h⟩ := hα
  obtain ⟨i, j, k⟩ := hγ
  have h₂ : α separatingDiagonal = 2 := by
    change (separatingValues 0 : ℝ) - (separatingValues 1 : ℝ) = 2
    norm_num [separatingValues]
  have h₅ : γ separatingDiagonal = 5 := by
    change (separatingValues 1 : ℝ) - (separatingValues 2 : ℝ) = 5
    norm_num [separatingValues]
  have h₇ : η separatingDiagonal = 7 := by
    rw [positive_nonsimple_root_eq_sum, LinearMap.add_apply, h₂, h₅]
    norm_num
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp only [h₂, h₅, h₇, nsmul_eq_mul] at h k <;>
    first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | norm_cast at h k; omega

theorem two_positive_generators (a : SplitDiagonal 3) (ha : StrictAnti a.val)
    {u v : SplitDiagonal 3 →ₗ[ℝ] ℝ}
    (hu : u ∈ positiveRestrictedRoots a) (hv : v ∈ positiveRestrictedRoots a)
    (hα : ∃ m n : ℕ, m • u + n • v = α)
    (hγ : ∃ m n : ℕ, m • u + n • v = γ) :
    (u = α ∧ v = γ) ∨ (u = γ ∧ v = α) := by
  obtain ⟨m, n, h⟩ := hα
  obtain ⟨i, j, k⟩ := hγ
  apply two_positive_generators_at_separator a ha hu hv
  · refine ⟨m, n, (LinearMap.congr_fun h separatingDiagonal).trans ?_⟩
    change (separatingValues 0 : ℝ) - (separatingValues 1 : ℝ) = 2
    norm_num [separatingValues]
  · refine ⟨i, j, (LinearMap.congr_fun k separatingDiagonal).trans ?_⟩
    change (separatingValues 1 : ℝ) - (separatingValues 2 : ℝ) = 5
    norm_num [separatingValues]

end FiniteMemory.Jordan.Native
