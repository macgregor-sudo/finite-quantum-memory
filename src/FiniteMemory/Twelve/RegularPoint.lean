module

public import FiniteMemory.Twelve.RegularPoint.Semialgebraic
public import FiniteMemory.Twelve.RegularPoint.GraphForm
public import AcceptedRootAtomAdapter

/-!
Step 2 of the proof of Theorem 6.9 (a regular point).

`RegularPoint.Semialgebraic` gives a psd section `X` of the lift over a nonempty open set `V` of
chart parameters, differentiable on `V`. `RegularPoint.GraphForm` picks a point `z₁ ∈ V` of maximal
rank, so that the rank is constant near `z₁`, and puts a psd family of locally constant rank in
graph form. This file moves `z₁` to the chart origin: an automorphism `g` of the Albert algebra
sends the atom `atomChart 0 = E₁₁` to `atomChart z₁` (transitivity on atoms), and the chart
coordinates `ψ(z)` of `g(atomChart z)` depend differentiably on `z` with `ψ 0 = z₁`. The lift
`F'` is `F` with projection `g⁻¹ ∘ χ` and dual factors `B_{g q}`; its section over `atomChart z`
is `X(ψ z)`.

`RegularPointStatement` asks only for some factored lift of the same size with a regular point;
the lift built here is the given one composed with an automorphism, as in the printed proof.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RegularAux

open AlbertSequential Filter Topology Matrix
open scoped Matrix ComplexOrder

/-! ### Composing a factored lift with an automorphism -/

/-- `F` with projection `g⁻¹ ∘ χ` and dual factors `q ↦ B_{g q}`. -/
def transport {k : ℕ} (F : FactoredLift k) (g : NativeAlbertAutomorphism) : FactoredLift k where
  slice := F.slice
  hermitian := F.hermitian
  projection := g.symm.linearEquiv.toLinearMap ∘ₗ F.projection
  image_psd := by
    rw [LinearMap.coe_comp, Set.image_comp, F.image_psd]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact g.symm.map_isPositive hy
    · intro hx
      refine ⟨g.linearEquiv x, g.map_isPositive hx, ?_⟩
      change g.linearEquiv.symm (g.linearEquiv x) = x
      exact g.linearEquiv.symm_apply_apply x
  dual q := F.dual (g.linearEquiv q)
  dual_psd q hq := F.dual_psd _ (g.map_isAtom hq)
  dual_pairing q hq X := by
    rw [F.dual_pairing _ (g.map_isAtom hq) X]
    change tracePairing (g.linearEquiv q) (F.projection X) =
      tracePairing q (g.linearEquiv.symm (F.projection X))
    conv_lhs => rw [← g.linearEquiv.apply_symm_apply (F.projection X)]
    exact g.map_tracePairing _ _

theorem transport_isReal {k : ℕ} {F : FactoredLift k} (hF : F.IsReal)
    (g : NativeAlbertAutomorphism) : (transport F g).IsReal :=
  ⟨hF.1, fun _ hq => hF.2 _ (g.map_isAtom hq)⟩

/-! ### Moving a chart point to the origin -/

open scoped AlbertSequential.NativeCayley in
/-- An automorphism `g` and a chart map `ψ`, differentiable at `0` with `ψ 0 = z₁`, such that
`atomChart (ψ z) = g (atomChart z)` near `0`. -/
theorem exists_chart_transport (z₁ : ChartSpace) :
    ∃ (g : NativeAlbertAutomorphism) (ψ : ChartSpace → ChartSpace), ψ 0 = z₁ ∧
      DifferentiableAt ℝ ψ 0 ∧ ∀ᶠ z in 𝓝 0, atomChart (ψ z) = g.linearEquiv (atomChart z) := by
  obtain ⟨g₁, hg₁⟩ := atom_to_diagAtom0 (atomChart 0) (isAtom_atomChart 0)
  obtain ⟨g₂, hg₂⟩ := atom_to_diagAtom0 (atomChart z₁) (isAtom_atomChart z₁)
  let g := NativeAlbertAutomorphism.comp g₂.symm g₁
  have hg : g.linearEquiv (atomChart 0) = atomChart z₁ := by
    change g₂.linearEquiv.symm (g₁.linearEquiv (atomChart 0)) = _
    rw [hg₁, ← hg₂, LinearEquiv.symm_apply_apply]
  have hpos : 0 < (g.linearEquiv (atomChart 0)).1 0 := by
    rw [hg, atomChart_eq_affine, NativeCayley.affineAtomEmbedding_pivot]
    exact inv_pos.mpr (WindowProbability.chartDyad_trace_pos _ _)
  let gL : Albert →L[ℝ] Albert := LinearMap.toContinuousLinearMap g.linearEquiv.toLinearMap
  have hid : Differentiable ℝ (fun z : ChartSpace => (toOctPair z : NativeCayley.AffineCoordinates)) :=
    differentiable_id
  have hchart : Differentiable ℝ (fun z : ChartSpace => atomChart z) := by
    have h := ((NativeCayley.contDiff_affineAtomEmbedding (n := 1)).differentiable
      one_ne_zero).comp hid
    convert h using 1
    funext z
    exact atomChart_eq_affine z
  have ha : Differentiable ℝ (fun z : ChartSpace => g.linearEquiv (atomChart z)) :=
    gL.differentiable.comp hchart
  have hpiv : Continuous fun p : Albert => p.1 0 := (continuous_apply 0).comp continuous_fst
  have hfp : DifferentiableAt ℝ NativeCayley.firstPivotCoordinates
      (g.linearEquiv (atomChart 0)) :=
    ((NativeCayley.contDiffOn_firstPivotCoordinates (n := 1)).contDiffAt
      ((isOpen_lt continuous_const hpiv).mem_nhds hpos)).differentiableAt one_ne_zero
  refine ⟨g, fun z => (NativeCayley.firstPivotCoordinates (g.linearEquiv (atomChart z)) :
    ChartSpace), ?_, ?_, ?_⟩
  · change NativeCayley.firstPivotCoordinates (g.linearEquiv (atomChart 0)) = z₁
    rw [hg, atomChart_eq_affine, NativeCayley.firstPivotCoordinates_affineAtomEmbedding]
    rfl
  · exact hfp.comp (0 : ChartSpace) (ha 0)
  · have hev : ∀ᶠ z in 𝓝 (0 : ChartSpace), 0 < (g.linearEquiv (atomChart z)).1 0 :=
      continuousAt_const.eventually_lt (hpiv.comp ha.continuous).continuousAt hpos
    filter_upwards [hev] with z hz
    refine (atomChart_eq_affine _).trans ?_
    exact NativeCayley.affineAtomEmbedding_firstPivotCoordinates
      (g.map_isAtom (isAtom_atomChart z)) hz

/-! ### From a transported section to a regular point -/

theorem regularPoint_of_family {k : ℕ} (F : FactoredLift k) (g : NativeAlbertAutomorphism)
    (G : ChartSpace → Matrix (Fin k) (Fin k) ℂ)
    (hdiff : ∀ i l, DifferentiableAt ℝ (fun z => G z i l) 0)
    (hsec : ∀ᶠ z in 𝓝 0, ∃ h : G z ∈ F.slice, (G z).PosSemidef ∧
      F.projection ⟨G z, h⟩ = g.linearEquiv (atomChart z))
    (hrank : ∀ᶠ z in 𝓝 0, (G z).rank ≤ (G 0).rank) :
    ∃ R : RegularPoint (transport F g), (∀ z i l, (G z i l).im = 0) → R.IsReal := by
  have hne : G 0 ≠ 0 := by
    intro h0
    obtain ⟨h, -, hp⟩ := hsec.self_of_nhds
    have hz : (⟨G 0, h⟩ : F.slice) = 0 := Subtype.ext h0
    rw [hz, map_zero] at hp
    have h1 := (isAtom_atomChart 0).2
    have h2 : atomChart 0 = 0 := g.linearEquiv.injective (by rw [← hp, map_zero])
    rw [h2] at h1
    simp only [albertTrace] at h1
    exact absurd h1 (by change ∑ _i : Fin 3, (0 : ℝ) ≠ 1; simp)
  obtain ⟨j, m, e, U, Z, C, hj, hU, hZ0, hZd, hCc, hC0, hgraph, hreal⟩ :=
    exists_graph_form G hdiff ((hsec.and hrank).mono fun z hz => ⟨hz.1.choose_spec.1, hz.2⟩) hne
  have hZD : DifferentiableAt ℝ (fun z => (Z z : Fin m → Fin j → ℂ)) 0 :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun l => hZd i l
  let R : RegularPoint (transport F g) :=
    { j := j, m := m, e := e, one_le_j := hj, U := U, U_unitary := hU, Z := Z, C := C,
      D := fderiv ℝ (fun z => (Z z : Fin m → Fin j → ℂ)) 0
      Z_zero := hZ0
      Z_deriv := hZD.hasFDerivAt
      C_cont := continuousAt_pi.2 fun i => continuousAt_pi.2 fun l => hCc i l
      C_posDef := hC0
      section_mem := by
        filter_upwards [hsec, hgraph] with z hz hzg
        obtain ⟨h, -, hp⟩ := hz
        refine ⟨⟨G z, h⟩, hzg, ?_⟩
        change g.linearEquiv.symm (F.projection ⟨G z, h⟩) = atomChart z
        rw [hp, LinearEquiv.symm_apply_apply] }
  exact ⟨R, hreal⟩

/-! ### The chart data -/

/-- An automorphism `g` and a psd family `H`, differentiable at `0`, in the slice of `F` over
`g (atomChart z)` near `0`, whose rank near `0` is at most its rank at `0`. -/
theorem exists_transported_section {k : ℕ} (F : FactoredLift k) :
    ∃ (g : NativeAlbertAutomorphism) (H : ChartSpace → Matrix (Fin k) (Fin k) ℂ),
      DifferentiableAt ℝ (fun z => (H z : Fin k → Fin k → ℂ)) 0 ∧
      (∀ᶠ z in 𝓝 0, ∃ h : H z ∈ F.slice, (H z).PosSemidef ∧
        F.projection ⟨H z, h⟩ = g.linearEquiv (atomChart z)) ∧
      ∀ᶠ z in 𝓝 0, (H z).rank ≤ (H 0).rank := by
  obtain ⟨V, hVo, hVne, X, hXsec, hXd⟩ := exists_open_section F.toProjectedHermitianLift
  have hXc : ContinuousOn X V := fun z hz => (hXd z hz).continuousAt.continuousWithinAt
  obtain ⟨z₁, hz₁V, W, hWo, hz₁W, hWV, hWrank⟩ := exists_const_rank hVo hVne hXc
  obtain ⟨g, ψ, hψ0, hψd, hψchart⟩ := exists_chart_transport z₁
  have hX1 : DifferentiableAt ℝ (fun w => (X w : Fin k → Fin k → ℂ)) (ψ 0) := by
    rw [hψ0]
    exact hXd z₁ hz₁V
  have hW : ∀ᶠ z in 𝓝 (0 : ChartSpace), ψ z ∈ W :=
    hψd.continuousAt.preimage_mem_nhds (hWo.mem_nhds (by rw [hψ0]; exact hz₁W))
  refine ⟨g, fun z => X (ψ z), hX1.comp (0 : ChartSpace) hψd, ?_, ?_⟩
  · filter_upwards [hW, hψchart] with z hz hc
    obtain ⟨h, hpsd, hp⟩ := hXsec (ψ z) (hWV hz)
    exact ⟨h, hpsd, hp.trans hc⟩
  · filter_upwards [hW] with z hz
    rw [hWrank _ hz, hψ0]

/-! ### The statements of step 2, complex and real -/

theorem regularPoint : RegularPointStatement := by
  intro k F
  obtain ⟨g, H, hHd, hsec, hrank⟩ := exists_transported_section F
  obtain ⟨R, -⟩ := regularPoint_of_family F g H
    (fun i l => differentiableAt_pi.1 (differentiableAt_pi.1 hHd i) l) hsec hrank
  exact ⟨transport F g, ⟨R⟩⟩

theorem realRegularPoint : RealRegularPointStatement := by
  intro k F hF
  obtain ⟨g, H, hHd, hsec, hrank⟩ := exists_transported_section F
  let G : ChartSpace → Matrix (Fin k) (Fin k) ℂ := fun z => (H z).map fun c => (c.re : ℂ)
  have hGH : ∀ z, H z ∈ F.slice → G z = H z := fun z h => by
    ext i l
    apply Complex.ext
    · simp [G]
    · simp [G, hF.1 _ h i l]
  have hGHev : ∀ᶠ z in 𝓝 0, G z = H z := hsec.mono fun z hz => hGH z hz.choose
  have hG0 : G 0 = H 0 := hGHev.self_of_nhds
  have hdiff : ∀ i l, DifferentiableAt ℝ (fun z => G z i l) 0 := fun i l => by
    have h := (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt.comp (0 : ChartSpace)
      (differentiableAt_pi.1 (differentiableAt_pi.1 hHd i) l)
    convert h using 1
    funext z
    simp [G]
  have hsecG : ∀ᶠ z in 𝓝 0, ∃ h : G z ∈ F.slice, (G z).PosSemidef ∧
      F.projection ⟨G z, h⟩ = g.linearEquiv (atomChart z) := by
    filter_upwards [hsec, hGHev] with z hz hzG
    simp only [hzG]
    exact hz
  have hrankG : ∀ᶠ z in 𝓝 0, (G z).rank ≤ (G 0).rank := by
    filter_upwards [hrank, hGHev] with z hz hzG
    rw [hzG, hG0]
    exact hz
  obtain ⟨R, hR⟩ := regularPoint_of_family F g G hdiff hsecG hrankG
  exact ⟨transport F g, transport_isReal hF g, R, hR fun z i l => by simp [G]⟩

end FiniteMemory.Twelve.RegularAux

namespace FiniteMemory.Twelve

/-- Step 2, complex version. -/
theorem regularPointStatement : RegularPointStatement := RegularAux.regularPoint

/-- Step 2, real version (a real slice admits a real section). -/
theorem realRegularPointStatement : RealRegularPointStatement := RegularAux.realRegularPoint

end FiniteMemory.Twelve
