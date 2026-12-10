module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Zorn
public import Mathlib.Order.Filter.AtTopBot.Finite

@[expose] public section

open Filter Set Topology

namespace FiniteMemory.Chains

/-- Nonempty closed sets within a given closed system, forward invariant under its designated step. -/
def InvariantClosedWithin {X : Type*} [TopologicalSpace X] (W : Set X) (f : X → X) :
    Set (Set X) :=
  {C | C ⊆ W ∧ C.Nonempty ∧ IsClosed C ∧ MapsTo f C C}

/-- Every nonempty compact closed invariant system contains a minimal subsystem. -/
theorem exists_minimalClosedInvariant {X : Type*} [TopologicalSpace X] {W : Set X} {f : X → X}
    (hWc : IsCompact W) (hWcl : IsClosed W) (hWne : W.Nonempty) (hWf : MapsTo f W W) :
    ∃ M : Set X, Minimal (· ∈ InvariantClosedWithin W f) M := by
  let C := InvariantClosedWithin W f
  have hWC : W ∈ C := ⟨Subset.rfl, hWne, hWcl, hWf⟩
  have hbound : ∀ chain ⊆ C, IsChain (· ⊆ ·) chain → chain.Nonempty →
      ∃ V ∈ C, ∀ U ∈ chain, V ⊆ U := by
    intro chain hsub hchain hcn
    let V := ⋂₀ chain
    have hV : ∀ U ∈ chain, V ⊆ U := fun U hU => sInter_subset_of_mem hU
    have hd : DirectedOn (· ⊇ ·) chain := by
      intro U hU T hT
      rcases hchain.total hU hT with h | h
      · exact ⟨U, hU, Subset.rfl, h⟩
      · exact ⟨T, hT, h, Subset.rfl⟩
    have hVne : V.Nonempty := by
      let _ : Nonempty chain := hcn.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hd (fun U hU => (hsub hU).2.1)
        (fun U hU => hWc.of_isClosed_subset (hsub hU).2.2.1 (hsub hU).1)
        (fun U hU => (hsub hU).2.2.1)
    have hVcl : IsClosed V := isClosed_sInter (fun U hU => (hsub hU).2.2.1)
    have hVf : MapsTo f V V := by
      intro x hx
      exact mem_sInter.mpr fun U hU => (hsub hU).2.2.2 (hV U hU hx)
    obtain ⟨U, hU⟩ := hcn
    exact ⟨V, ⟨(hV U hU).trans (hsub hU).1, hVne, hVcl, hVf⟩, hV⟩
  obtain ⟨M, _, hM⟩ := zorn_superset_nonempty C hbound W hWC
  exact ⟨M, hM⟩

/-- In a minimal subsystem, every tail of the forward orbit of each point is dense. -/
theorem mem_closure_iterateTail {X : Type*} [TopologicalSpace X] {W M : Set X} {f : X → X}
    (hf : Continuous f) (hM : Minimal (· ∈ InvariantClosedWithin W f) M) {x : X} (hx : x ∈ M)
    (N : ℕ) : x ∈ closure (range fun n : ℕ => f^[n+N] x) := by
  let R := range fun n : ℕ => f^[n+N] x
  have hi : ∀ n, f^[n] x ∈ M := (hM.1.2.2.2.iterate · hx)
  have hRM : R ⊆ M := by
    rintro _ ⟨n, rfl⟩
    exact hi (n+N)
  have hCM : closure R ⊆ M := closure_minimal hRM hM.1.2.2.1
  have hR : MapsTo f R R := by
    rintro y ⟨n, rfl⟩
    refine ⟨n+1, ?_⟩
    change f^[n+1+N] x = f (f^[n+N] x)
    rw [show n+1+N = (n+N)+1 by omega, Function.iterate_succ_apply']
  have hC : MapsTo f (closure R) (closure R) := by
    intro y hy
    have hFR : MapsTo f R (closure R) := hR.mono_right subset_closure
    have hpre : closure R ⊆ f ⁻¹' closure R :=
      closure_minimal hFR (isClosed_closure.preimage hf)
    exact hpre hy
  have hne : (closure R).Nonempty := (range_nonempty _).mono subset_closure
  exact hM.2 ⟨hCM.trans hM.1.1, hne, isClosed_closure, hC⟩ hCM hx

/-- A bounded natural-valued statistic attains its maximum at a recurrent point of a
minimal compact system. The return times can be chosen strictly increasing. -/
theorem exists_maximalRecurrent {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {W : Set X} {f : X → X}
    (hf : Continuous f) (hWc : IsCompact W) (hWcl : IsClosed W) (hWne : W.Nonempty)
    (hWf : MapsTo f W W) (r : X → ℕ) {d : ℕ} (hr : ∀ x ∈ W, r x ≤ d) :
    ∃ M : Set X, Minimal (· ∈ InvariantClosedWithin W f) M ∧
      ∃ x ∈ M, (∀ y ∈ M, r y ≤ r x) ∧
        ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (fun n => f^[m n] x) atTop (𝓝 x) := by
  classical
  obtain ⟨M, hM⟩ := exists_minimalClosedInvariant hWc hWcl hWne hWf
  have hne : ∃ k ≤ d, ∃ x ∈ M, r x = k := by
    obtain ⟨x, hx⟩ := hM.1.2.1
    exact ⟨r x, hr x (hM.1.1 hx), x, hx, rfl⟩
  let rmax := Nat.findGreatest (fun k => ∃ x ∈ M, r x = k) d
  have hm : ∃ x ∈ M, r x = rmax := by
    obtain ⟨k, hkd, hk⟩ := hne
    exact Nat.findGreatest_spec (P := fun k => ∃ x ∈ M, r x = k) hkd hk
  obtain ⟨x, hx, hxr⟩ := hm
  have hmax : ∀ y ∈ M, r y ≤ r x := by
    intro y hy
    rw [hxr]
    exact Nat.le_findGreatest (hr y (hM.1.1 hy)) ⟨y, hy, rfl⟩
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hret (N : ℕ) : ∃ m ≥ N, f^[m] x ∈ U N := by
    have hxR := mem_closure_iterateTail hf hM hx N
    obtain ⟨_, hy, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp hxR (U N) (hU.mem N)
    exact ⟨n+N, by omega, hy⟩
  choose u hu hUu using hret
  have ht : Tendsto (fun n => f^[u n] x) atTop (𝓝 x) := hU.tendsto hUu
  obtain ⟨v, hvm, huv⟩ := strictMono_subseq_of_id_le hu
  exact ⟨M, hM, x, hx, hmax, u ∘ v, huv, ht.comp hvm.tendsto_atTop⟩

end FiniteMemory.Chains
