module

public import FiniteMemoryTargets.PublicModel
public import FiniteMemoryTargets.DynamicsBridge
public import FiniteMemory.Stationary.Criterion

public section
namespace FiniteMemoryTargets
open FiniteMemory

/-- A function with a Zariski-dense quasi-realization on the Albert algebra has no finite CP
realization. -/
theorem public_albert_exclusion {A : Type*} {N} (J : JordanSpace N) (M : Model A N)
    (p : List A → ℝ) (hp : models M p J) (h : isAlbert J) (d : ℕ) : ¬ realizes p d := by
  intro hd
  obtain ⟨C⟩ := (realizes_iff (lawOfModels hp) d).mp hd
  obtain ⟨m,_,hj⟩ := (publicData J).embedding_of_finiteRealization (nativeModelOf hp)
    (publicData_simple J) (publicData_rank J) (publicBasis N) (nativeModelOf_dense hp)
    (nativeModelOf_minimal hp) C
  exact ((publicData J).finiteHermitianEmbedding_iff_not_isAlbert (publicData_simple J)).mp
    ⟨m,hj⟩ ((publicData_isAlbert J).mpr h)

end FiniteMemoryTargets
