module

public import FiniteMemory.Twelve.CodimensionTwo.RichPoint

/-!
Step 7 of the proof of Theorem 6.9 (codimension at least two): `11 + α ≤ ϱ + ν` when `α, ν ≥ 2`,
called (I4) in this package, as `Codim.codimTwo : Rows.CodimTwo`.

The printed proof bounds the dimension of `Y`, the closure in `ℙ(R)` of the image of the pairs
`([n], [ξ])`, by a count of the values `ξ(v)` and a degree argument for a hypersurface. The proof
here works with polynomial curves, tangent spaces and fact (iii). Notation of `Rows.Inequalities`
and `TangentSpaces`; a good point is a point of the incidence where the annihilator has least
dimension.
Assume `ϱ + ν ≤ 10 + α`. By `glue`, `Bs` maps `Hsp × Hsp` into a line `ℂ N`. Take the rich
good point `(n, ξ)` of `rich`, `s = ev ξ ≠ 0`.

* `caseZero` (`g = 0` on `Hsp`): `L = ev(Hsp)` consists of pure spinors and `0`, so `dim L ≤ 5`
  (fact (iii)). By `tangent_step`, `x · s ∈ n · L` for every `x ⊥ n`; the map `x ↦ x · s` on `n^⊥`
  has kernel in the isotropic `Ann s`, so its image has dimension `≥ 9 − 5 = 4`, while
  `dim n · L ≤ 5 − 2` because `ev` has rank `≥ 2` on `R_n ⊆ Hsp`.
* `caseLine` (`g ≢ 0` on `Hsp`): `g = f N` on `Hsp`; `θ(s) · s = 0` along `η₀ + t η` gives
  `N · ev η = 0` on `Hsp`. A good point `(n', ξ')` with `ev ξ' ≠ 0` and `(n', N) ≠ 0` then gives,
  by the polarized Clifford relation, `2 (n', N) ev ξ' = 0`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Codim

open Polynomial Module FiniteMemory.Twelve FiniteMemory.Twelve.CodimPoly
  FiniteMemory.Twelve.CodimCurve FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.Rows

/-- A nonzero `N` pairs nontrivially with some nonzero null vector. -/
theorem exists_null_polar_ne {N : SpinVec} (hN : N ≠ 0) : ∃ n, NullNZ n ∧ polar n N ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ (i : Fin 9) (c : ℂ), c ^ 2 = 1 → N 0 = c * N i.succ := by
    intro i c hc
    set n : SpinVec := Pi.single 0 1 + c • Pi.single i.succ 1 with hn
    have h0 : n 0 = 1 := by simp [n, (Fin.succ_ne_zero i).symm]
    have hs : ∀ k : Fin 9, n k.succ = if k = i then c else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [n, Fin.succ_ne_zero]
      · simp [n, Fin.succ_ne_zero, hk]
    have hq : qform n = 0 := by
      simp only [qform, h0, hs]
      simp [hc]
    have hne : n ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have := hcon n ⟨hne, hq⟩
    simp only [polar, h0, hs] at this
    simp at this
    linear_combination this
  apply hN
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · have h1 := key 0 1 (by norm_num)
    have h2 := key 0 (-1) (by norm_num)
    show N 0 = 0
    linear_combination (h1 + h2) / 2
  · have h1 := key i 1 (by norm_num)
    have h2 := key i (-1) (by norm_num)
    show N i.succ = 0
    linear_combination (h2 - h1) / 2

/-- The annihilator of a nonzero spinor is totally isotropic, so has dimension `≤ 5`. -/
theorem ann_le_five {M : HalfSpinModel} {s : Spinor} (hs : s ≠ 0) : finrank ℂ (M.ann s) ≤ 5 := by
  have hq : ∀ a ∈ M.ann s, qform a = 0 := by
    intro a ha
    have h0 : M.act a s = 0 := ha
    have := M.clifford a s
    rw [h0, map_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_right hs
  apply finrank_le_five_of_isotropic
  intro a ha b hb
  have h := qform_add a b
  rw [hq a ha, hq b hb, hq _ ((M.ann s).add_mem ha hb)] at h
  have : (2 : ℂ) * polar a b = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

section cases

variable {H : HessianData} {M : HalfSpinModel} (hI : M.FactI)
  {Bθ : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec} (hθ2 : ∀ s, Bθ s s = 0 ↔ (s = 0 ∨ M.IsPure s))
  (v : Fin H.j → ℂ) (hν : 2 ≤ nu H M)

include hI hθ2 hν in
/-- Case `g = 0` on `Hsp`: dimension `4` against `3`. -/
theorem caseZero (hIII : M.FactIII) (hA : ∀ η ∈ Hsp H M, gq Bθ v η = 0)
    {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) (hs : ev v ξ ≠ 0) {a b : Cols H}
    (haR : a ∈ Rsp H) (haK : Kfull H M n a = 0) (hbR : b ∈ Rsp H) (hbK : Kfull H M n b = 0)
    (ha0 : ev v a ≠ 0) (hab : ev v b ∉ ℂ ∙ ev v a) : False := by
  set L := (Hsp H M).map (ev v)
  have hL : finrank ℂ L ≤ 5 := by
    apply hIII
    rintro _ ⟨η, hη, rfl⟩ hne
    have := hA η hη
    rw [gq, hθ2] at this
    exact this.resolve_left hne
  set s := ev v ξ
  set P := LinearMap.ker (polarB n)
  set φ := (M.act.flip s).domRestrict P
  have hker : finrank ℂ (LinearMap.ker φ) ≤ 5 := by
    have hle : (LinearMap.ker φ).map P.subtype ≤ M.ann s := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have := Submodule.finrank_mono hle
    rw [Submodule.finrank_map_subtype_eq] at this
    exact this.trans (ann_le_five hs)
  have hφ : finrank ℂ (LinearMap.range φ) + finrank ℂ (LinearMap.ker φ) = 9 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rwa [finrank_perp hg.1.1.1] at this
  set ψ := (M.act n).domRestrict L
  have hle : LinearMap.range φ ≤ LinearMap.range ψ := by
    rintro _ ⟨⟨x, hxP⟩, rfl⟩
    have hp : polar n x = 0 := by
      have : polarB n x = 0 := hxP
      rwa [polarB_apply] at this
    obtain ⟨τ₀, hτH, -, hτK, -⟩ := tangent_step hI hθ2 v hν hg hp
    have h := congrArg (ev v) hτK
    rw [map_add, ev_K, ev_K, map_zero] at h
    refine ⟨⟨ev v (-τ₀), ⟨-τ₀, (Hsp H M).neg_mem hτH, rfl⟩⟩, ?_⟩
    show M.act n (ev v (-τ₀)) = M.act.flip s x
    rw [map_neg, map_neg, LinearMap.flip_apply]
    exact neg_eq_of_add_eq_zero_left h
  have hψker : 2 ≤ finrank ℂ (LinearMap.ker ψ) := by
    have haH := Rn_le_H hg haR haK
    have hbH := Rn_le_H hg hbR hbK
    have hk : ∀ c, Kfull H M n c = 0 → ∀ hc : ev v c ∈ L,
        (⟨ev v c, hc⟩ : L) ∈ LinearMap.ker ψ := by
      intro c hcK hc
      show M.act n (ev v c) = 0
      rw [← ev_K, hcK, map_zero]
    refine two_le_finrank (hk a haK ⟨a, haH, rfl⟩) (hk b hbK ⟨b, hbH, rfl⟩) ?_ ?_
    · intro h; exact ha0 (congrArg Subtype.val h)
    · intro h; apply hab
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  have hψ := LinearMap.finrank_range_add_finrank_ker ψ
  have := Submodule.finrank_mono hle
  omega

include hI hθ2 hν in
/-- Case `g ≢ 0` on `Hsp`: the line `N` kills `ev(Hsp)`, against the Clifford relation. -/
theorem caseLine (hθ1 : ∀ s, M.act (Bθ s s) s = 0) (hc : rho H + nu H M ≤ 10 + alpha H M)
    {η₀ : Cols H} (hη₀ : η₀ ∈ Hsp H M) (hne : gq Bθ v η₀ ≠ 0)
    {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) (hs : ev v ξ ≠ 0) : False := by
  obtain ⟨N, hN⟩ := glue hI hθ2 v hν hc
  have hBN : ∀ η ∈ Hsp H M, ∀ η' ∈ Hsp H M, ∃ c : ℂ, Bs Bθ v η η' = c • N :=
    fun η hη η' hη' => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hN η hη η' hη'); exact ⟨c, hc.symm⟩
  have hgN : ∀ η ∈ Hsp H M, ∃ c : ℂ, gq Bθ v η = c • N := by
    intro η hη
    obtain ⟨c, hc⟩ := hBN η hη η hη
    refine ⟨c / 2, ?_⟩
    rw [Bs_self] at hc
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hθ : ∀ ζ, M.act (gq Bθ v ζ) (ev v ζ) = 0 := fun ζ => hθ1 _
  obtain ⟨c0, hc0⟩ := hgN η₀ hη₀
  have hc00 : c0 ≠ 0 := by rintro rfl; rw [zero_smul] at hc0; exact hne hc0
  have hN0 : N ≠ 0 := by rintro rfl; rw [smul_zero] at hc0; exact hne hc0
  have hA : M.act N (ev v η₀) = 0 := by
    have := hθ η₀
    rw [hc0, map_smul, LinearMap.smul_apply] at this
    exact (smul_eq_zero.mp this).resolve_left hc00
  have hkill : ∀ η ∈ Hsp H M, M.act N (ev v η) = 0 := by
    intro η hη
    obtain ⟨c1, hc1⟩ := hBN η₀ hη₀ η hη
    obtain ⟨c2, hc2⟩ := hgN η hη
    by_contra hB
    have hpoly : ∀ t : ℂ, (c0 + c1 * t + c2 * t ^ 2) * t = 0 := by
      intro t
      have e1 : gq Bθ v (η₀ + t • η) = (c0 + c1 * t + c2 * t ^ 2) • N := by
        rw [gq_add_smul, hc0, hc1, hc2]; module
      have e2 : M.act N (ev v (η₀ + t • η)) = t • M.act N (ev v η) := by
        rw [map_add, map_smul, map_add, map_smul, hA, zero_add]
      have := hθ (η₀ + t • η)
      rw [e1, map_smul, LinearMap.smul_apply, e2, smul_smul] at this
      exact (smul_eq_zero.mp this).resolve_right hB
    have h1 := hpoly 1
    have h2 := hpoly (-1)
    have h3 := hpoly 2
    exact hc00 (by linear_combination h1 - (1 / 3 : ℂ) * h2 - (1 / 6 : ℂ) * h3)
  obtain ⟨n₂, hn₂, hp₂⟩ := exists_null_polar_ne hN0
  obtain ⟨nc, hncP, hncq, hnc0, hnc1⟩ := exists_curve_between hg.1.1.1 hn₂.1 hg.1.1.2 hn₂.2
  have hk0 : kerdim H M (nc 0) = alpha H M := by rw [hnc0]; exact hg.1.2.1
  obtain ⟨σ, hσP, hσR, hσK, hσ0⟩ := exists_section (Rsp H) (Kfull H M) hncP 0
    (hmax_curve hncq hk0) hg.1.2.2.1 (by rw [hnc0]; exact hg.1.2.2.2.1)
  have hf1 := cof_good (M := M) hncP hncq hσP hσR hσK (t₀ := 0) (by rw [hnc0, hσ0]; exact hg)
  have hf2 := (hσP.map (ev v)).finite_zero (t₀ := 0) (by simpa [hσ0] using hs)
  have hf3 := (hncP.map (polarB.flip N)).finite_zero (t₀ := 1)
    (by simpa [hnc1, polarB_apply] using hp₂)
  obtain ⟨t, ht⟩ := exists_off ((hf1.union hf2).union hf3)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
  obtain ⟨⟨hgt, hst⟩, hpt⟩ := ht
  have h1 : M.act (nc t) (ev v (σ t)) = 0 := by rw [← ev_K, hσK t, map_zero]
  have h2 : M.act N (ev v (σ t)) = 0 := hkill _ (good_mem hgt)
  have h3 := cliff_polar M (nc t) N (ev v (σ t))
  rw [h1, h2, map_zero, map_zero, add_zero] at h3
  have h4 : (2 * polar (nc t) N) ≠ 0 :=
    mul_ne_zero two_ne_zero (by simpa [polarB_apply] using hpt)
  exact hst ((smul_eq_zero.mp h3.symm).resolve_left h4)

end cases

/-- (I4), for step 7: `11 + α ≤ ϱ + ν` when `α, ν ≥ 2`. -/
theorem codimTwo : CodimTwo := by
  intro H M hM hI hII hIII _hIV _hj hα hν
  obtain ⟨Bθ, hθ1, hθ2⟩ := hII
  by_contra hc
  have hc' : rho H + nu H M ≤ 10 + alpha H M := by omega
  obtain ⟨v, n, ξ, hg, hs, a, b, haR, haK, hbR, hbK, ha0, hab⟩ := rich hM hα
  by_cases hA : ∀ η ∈ Hsp H M, gq Bθ v η = 0
  · exact caseZero hI hθ2 v hν hIII hA hg hs haR haK hbR hbK ha0 hab
  · push_neg at hA
    obtain ⟨η₀, hη₀, hne⟩ := hA
    exact caseLine hI hθ2 v hν hθ1 hc' hη₀ hne hg hs

end FiniteMemory.Twelve.Codim
