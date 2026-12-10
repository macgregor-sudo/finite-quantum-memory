module

public import FiniteMemoryTargets.EmbeddingBridge
public import FiniteMemoryTargets.FamilyBridge
public import FiniteMemoryTargets.AlbertExclusionBridge

/-! The least dimension of a CP realization of a stationary function on words, with sharp sizes for
every matrix and spin family. -/

public section
namespace FiniteMemoryTargets
open AlbertSequential FiniteMemory
variable {A : Type*} [Fintype A] {N : ℕ} (J : JordanSpace N) (M : Model A N) (p : List A → ℝ)
    (hp : models M p J) (hs : ∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w)
    (hl : ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup J, M.letter a = c • g)

include hp hs hl in
theorem public_classification :
    ((∃ d, realizes p d) ↔ ¬ isAlbert J) ∧
    (∀ d, realizes p d ↔ ∃ m ≤ d, ∃ φ, jordanRep (d := m) J φ) ∧
    (∀ d, IsLeast {k | realizes p k} d → stationaryDevice p d) ∧
    (∀ n ≥ 3, (matrixType J ℝ n ∨ matrixType J ℂ n → IsLeast {k | realizes p k} n) ∧
       (matrixType J (Quaternion ℝ) n → IsLeast {k | realizes p k} (2*n))) ∧
    (∀ m ≥ 2, spinType J m → IsLeast {k | realizes p k} (2^(m/2))) := by
  let D := publicData J
  let L := nativeModelOf hp
  let E (d : ℕ) := Nonempty (FaithfulHermitianJordanEmbedding D.product d)
  have hD := publicData_simple J
  have hdense := nativeModelOf_dense hp
  have hmin := nativeModelOf_minimal hp
  have hletters := nativeModelOf_letters hp hl
  obtain ⟨hnorm,hstat⟩ := nativeModelOf_stationarity hp hs
  have sizes (d : ℕ) : realizes p d ↔ ∃ m ≤ d, E m :=
    (realizes_iff (lawOfModels hp) d).trans (D.finiteRealization_iff_embedding_le L hD
      (publicData_rank J) _ hdense hmin hletters hnorm hstat)
  have least (d : ℕ) (h : IsLeast {m | E m} d) : IsLeast {k | realizes p k} d := by
    refine ⟨(sizes d).mpr ⟨d,le_rfl,h.1⟩,?_⟩
    intro k hk
    obtain ⟨m,hm,he⟩ := (sizes k).mp hk
    exact (h.2 he).trans hm
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · rintro ⟨d,hd⟩ hJ
    exact public_albert_exclusion J M p hp hJ d hd
  · intro hJ
    obtain ⟨d,he⟩ := (D.finiteHermitianEmbedding_iff_not_isAlbert hD).mpr
      (fun ha => hJ ((publicData_isAlbert J).mp ha))
    exact ⟨d,(sizes d).mpr ⟨d,le_rfl,he⟩⟩
  · intro d
    exact (sizes d).trans (exists_congr fun m => and_congr_right fun _ => (public_embedding_iff J).symm)
  · intro d hd
    obtain ⟨m,hm,⟨j⟩⟩ := (sizes d).mp hd.1
    obtain ⟨C,hN,hS⟩ := D.exists_normalized_stationary_of_dense_embedding_le L j hD _ hdense
      hletters hmin hnorm hstat hm
    exact stationaryDevice_of_native C hN hS
  · intro n hn
    obtain ⟨h,hq⟩ := public_matrix_least_embeddings J n hn
    exact ⟨fun x => least n (h x), fun x => least (2*n) (hq x)⟩
  · intro m hm h
    exact least _ (public_spin_least_embeddings J m hm h)

end FiniteMemoryTargets
