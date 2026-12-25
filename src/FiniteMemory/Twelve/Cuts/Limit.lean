module

public import FiniteMemory.Twelve.Cuts.Gauge

/-!
Step 9 of the proof of Theorem 6.9, part 3: if every square Hankel block has a psd factorization of size
`d`, a cluster point of the normalized factors gives psd `A_u, B_v` of size `d` for all words, with
`tr(A_u B_v) = rec(uv)` and `tr A_u ≤ rec(u)`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.CutsAux

open FiniteMemoryTargets Matrix Topology Filter
open scoped ComplexOrder

/-- Psd matrices of real trace at most `c`. -/
def boundedPsd (d : ℕ) (c : ℝ) : Set (Mat d) :=
  {X | X.PosSemidef} ∩ {X | X.trace.re ≤ c}

theorem continuous_reTrace {d : ℕ} : Continuous (fun X : Mat d => X.trace.re) :=
  Complex.continuous_re.comp continuous_id.matrix_trace

open scoped Matrix.Norms.L2Operator in
theorem isCompact_boundedPsd (d : ℕ) (c : ℝ) : IsCompact (boundedPsd d c) := by
  have hcl : IsClosed (boundedPsd d c) :=
    isClosed_setOfPred_posSemidef.inter (isClosed_le continuous_reTrace continuous_const)
  refine (isCompact_closedBall (0 : Mat d) c).of_isClosed_subset hcl ?_
  intro X hX
  rw [mem_closedBall_zero_iff]
  exact (norm_le_matrixTrace hX.1).trans hX.2

theorem mem_of_mapClusterPt {X : Type*} [TopologicalSpace X] {s : ℕ → X} {x : X} {C : Set X}
    (hx : MapClusterPt x atTop s) (hC : IsClosed C) (hev : ∀ᶠ n in atTop, s n ∈ C) : x ∈ C := by
  by_contra h
  have hf := (mapClusterPt_iff_frequently.mp hx) Cᶜ (hC.isOpen_compl.mem_nhds h)
  obtain ⟨n, h1, h2⟩ := (hf.and_eventually hev).exists
  exact h1 h2

/-- Limit factors for all words. -/
theorem limit_factors (d : ℕ) (h : ∀ n, HasPSDFactorization (cutTable n n) d) :
    ∃ A B : List Letter → Mat d, (∀ u, (A u).PosSemidef) ∧ (∀ v, (B v).PosSemidef) ∧
      (∀ u v, pair (A u) (B v) = record (u ++ v)) ∧ (∀ u, (A u).trace.re ≤ record u) := by
  choose A B hA hB hAB htrA htrB using fun n => gauged_factors d n (h n)
  let s : ℕ → (List Letter → Mat d) × (List Letter → Mat d) := fun n => (A n, B n)
  let K := (Set.univ.pi fun _ : List Letter => boundedPsd d 2) ×ˢ
    (Set.univ.pi fun _ : List Letter => boundedPsd d d)
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_boundedPsd d 2).prod
    (isCompact_univ_pi fun _ => isCompact_boundedPsd d d)
  have hs : ∀ n, s n ∈ K := by
    intro n
    refine ⟨fun u _ => ⟨hA n u, (htrA n u).trans ?_⟩, fun v _ => ⟨hB n v, htrB n v⟩⟩
    have h1 := record_le_one u
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  obtain ⟨p, hmem, hcl⟩ := hK.exists_mapClusterPt (f := atTop) (u := s)
    (by rw [Filter.le_principal_iff, Filter.mem_map]; exact Filter.Eventually.of_forall hs)
  refine ⟨p.1, p.2, fun u => (hmem.1 u trivial).1, fun v => (hmem.2 v trivial).1, ?_, ?_⟩
  · intro u v
    have hc : Continuous (fun q : (List Letter → Mat d) × (List Letter → Mat d) =>
        pair (q.1 u) (q.2 v)) :=
      Complex.continuous_re.comp
        ((((continuous_apply u).comp continuous_fst).matrix_mul
          ((continuous_apply v).comp continuous_snd)).matrix_trace)
    have hC : IsClosed {q : (List Letter → Mat d) × (List Letter → Mat d) |
        pair (q.1 u) (q.2 v) = record (u ++ v)} := isClosed_eq hc continuous_const
    exact mem_of_mapClusterPt hcl hC (Filter.eventually_atTop.mpr
      ⟨max u.length v.length, fun n hn => hAB n u v (le_of_max_le_left hn)
        (le_of_max_le_right hn)⟩)
  · intro u
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hc : Continuous (fun q : (List Letter → Mat d) × (List Letter → Mat d) =>
        (q.1 u).trace.re) :=
      continuous_reTrace.comp ((continuous_apply u).comp continuous_fst)
    have hC : IsClosed {q : (List Letter → Mat d) × (List Letter → Mat d) |
        (q.1 u).trace.re ≤ record u + δ} := isClosed_le hc continuous_const
    exact mem_of_mapClusterPt hcl hC (Filter.eventually_atTop.mpr ⟨N, fun n hn =>
      (htrA n u).trans (by
        have h1 : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := by
          gcongr
        change record u + 1 / (n + 1) ≤ record u + δ
        linarith)⟩)

end FiniteMemory.Twelve.CutsAux
