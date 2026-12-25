module

public import FiniteMemory.Twelve.CodimensionTwo.KernelSections

/-!
Good points, tangent spaces and the rank-one gluing, for step 7 of the proof of Theorem 6.9.

Notation of `Rows.Inequalities`. `IncA n ξ`: the incidence in ambient form; `Good n ξ`: incidence
with `dim Ann ξ ≤ ν` (so `= ν`). For a column functional `v`, `ev ξ = ∑ v_s ξ_s`, `g ξ = θ(ev ξ)`
with `θ(s) = Bθ s s` (fact (ii)), `Bs` the polarization of `g`, and `Hsp` the span of all good `ξ`.

* `g_zero`: on the incidence `ev ξ` is pure or zero (fact (i), `ν ≥ 2`), so `g = 0` on every `R_n`;
* `tangent_step`: at a good point, for every `x ⊥ n` a polynomial curve in the incidence gives
  `τ ∈ Hsp ∩ R` with `K_x ξ + K_n τ = 0` and `Bs ξ τ = 0`;
* `Tsp n ξ = {ζ ∈ R : K_n ζ ∈ K_{n^⊥} ξ}` lies in `Hsp`, is killed by `Bs ξ`, and has dimension
  `≥ α + 9 − ν`;
* if `ϱ + ν ≤ 10 + α` then `Bs ξ` has rank `≤ 1` on `Hsp` for each good `ξ`, and (`glue`) `Bs` maps
  `Hsp × Hsp` into a single line.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Codim

open Polynomial Module FiniteMemory.Twelve FiniteMemory.Twelve.CodimPoly
  FiniteMemory.Twelve.CodimCurve FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.Rows

section incidence

variable (H : HessianData) (M : HalfSpinModel)

/-- The incidence, ambient form. -/
def IncA (n : SpinVec) (ξ : Cols H) : Prop :=
  NullNZ n ∧ kerdim H M n = alpha H M ∧ ξ ∈ Rsp H ∧ Kfull H M n ξ = 0 ∧ ξ ≠ 0

/-- A good point: on the incidence, with the least annihilator dimension. -/
def Good (n : SpinVec) (ξ : Cols H) : Prop := IncA H M n ξ ∧ finrank ℂ (annS H M ξ) ≤ nu H M

variable {H M}

theorem IncA.inc {n : SpinVec} {ξ : Cols H} (h : IncA H M n ξ) : Inc H M n ⟨ξ, h.2.2.1⟩ :=
  ⟨h.1, h.2.1, h.2.2.2.1, fun h0 => h.2.2.2.2 (congrArg Subtype.val h0)⟩

theorem IncA.nu_le {n : SpinVec} {ξ : Cols H} (h : IncA H M n ξ) :
    nu H M ≤ finrank ℂ (annS H M ξ) :=
  Nat.sInf_le ⟨n, ⟨ξ, h.2.2.1⟩, h.inc, rfl⟩

theorem Good.ann_eq {n : SpinVec} {ξ : Cols H} (h : Good H M n ξ) :
    finrank ℂ (annS H M ξ) = nu H M := le_antisymm h.2 h.1.nu_le

/-- The minimizer of `ν` is good. -/
theorem exists_good (hα : 1 ≤ alpha H M) : ∃ n ξ, Good H M n ξ := by
  obtain ⟨n0, ξ0, hI0⟩ := inc_nonempty H M hα
  obtain ⟨n, ξ, hI, hν⟩ : nu H M ∈ nuSet H M := Nat.sInf_mem ⟨_, n0, ξ0, hI0, rfl⟩
  exact ⟨n, ξ, ⟨hI.1, hI.2.1, ξ.2, hI.2.2.1, coe_ne_zero H hI.2.2.2⟩, hν.le⟩

/-! ### Off finite sets along polynomial curves -/

theorem finrank_annS_add (ξ : Cols H) :
    finrank ℂ (LinearMap.range ((Kfull H M).flip ξ)) + finrank ℂ (annS H M ξ) = 10 := by
  have := LinearMap.finrank_range_add_finrank_ker ((Kfull H M).flip ξ)
  rw [Module.finrank_fin_fun] at this
  exact this

theorem cof_U {n : ℂ → SpinVec} (hn : IsPoly n) (hq : ∀ t, qform (n t) = 0) {t₀ : ℂ}
    (h0 : NullNZ (n t₀)) (hk : kerdim H M (n t₀) = alpha H M) :
    {t | ¬ (NullNZ (n t) ∧ kerdim H M (n t) = alpha H M)}.Finite := by
  refine ((hn.finite_zero h0.1).union (rank_cofinite (Kfam H M) hn t₀)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at ht ⊢
  by_contra hcon
  push_neg at hcon
  apply ht
  have hnz : NullNZ (n t) := ⟨hcon.1, hq t⟩
  refine ⟨hnz, ?_⟩
  have h1 := alpha_le H M hnz
  have h2 := rank_add_kerdim H M (n t)
  have h3 := rank_add_kerdim H M (n t₀)
  omega

theorem cof_ann {σ : ℂ → Cols H} (hσ : IsPoly σ) {t₀ : ℂ}
    (h : finrank ℂ (annS H M (σ t₀)) ≤ nu H M) :
    {t | ¬ finrank ℂ (annS H M (σ t)) ≤ nu H M}.Finite := by
  refine (rank_cofinite (Kfull H M).flip hσ t₀).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq] at ht ⊢
  have h1 := finrank_annS_add (M := M) (σ t)
  have h2 := finrank_annS_add (M := M) (σ t₀)
  omega

theorem cof_good {n : ℂ → SpinVec} {σ : ℂ → Cols H} (hn : IsPoly n) (hq : ∀ t, qform (n t) = 0)
    (hσ : IsPoly σ) (hR : ∀ t, σ t ∈ Rsp H) (hK : ∀ t, Kfull H M (n t) (σ t) = 0) {t₀ : ℂ}
    (hg : Good H M (n t₀) (σ t₀)) : {t | ¬ Good H M (n t) (σ t)}.Finite := by
  refine (((cof_U hn hq hg.1.1 hg.1.2.1).union (hσ.finite_zero hg.1.2.2.2.2)).union
    (cof_ann hσ hg.2)).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at ht ⊢
  by_contra hcon
  push_neg at hcon
  exact ht ⟨⟨hcon.1.1.1, hcon.1.1.2, hR t, hK t, hcon.1.2⟩, hcon.2⟩

/-- Pick a point off finitely many finite sets. -/
theorem exists_off {S : Set ℂ} (hS : S.Finite) : ∃ t, t ∉ S := hS.infinite_compl.nonempty

theorem hmax_curve {n : ℂ → SpinVec} (hq : ∀ t, qform (n t) = 0) {t₀ : ℂ}
    (hk : kerdim H M (n t₀) = alpha H M) (t : ℂ) :
    finrank ℂ (LinearMap.range ((Kfull H M).compl₂ (Rsp H).subtype (n t))) ≤
      finrank ℂ (LinearMap.range ((Kfull H M).compl₂ (Rsp H).subtype (n t₀))) :=
  hmax H M hk (n t) (hq t)

end incidence

/-! ### The quadratic `g` and its polarization -/

section quad

variable {H : HessianData} {M : HalfSpinModel}

/-- `ev ξ = ∑ v_s ξ_s`. -/
def ev (v : Fin H.j → ℂ) : Cols H →ₗ[ℂ] Spinor where
  toFun ξ := ∑ s, v s • ξ s
  map_add' a b := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul, mul_comm]

theorem ev_K (v : Fin H.j → ℂ) (n : SpinVec) (ξ : Cols H) :
    ev v (Kfull H M n ξ) = M.act n (ev v ξ) := by
  simp [ev, Kfull_apply, map_sum, map_smul]

theorem annS_le_ann (v : Fin H.j → ℂ) (ξ : Cols H) : annS H M ξ ≤ M.ann (ev v ξ) := by
  intro x hx
  have h0 : Kfull H M x ξ = 0 := hx
  show M.act.flip (ev v ξ) x = 0
  rw [LinearMap.flip_apply, ← ev_K, h0, map_zero]

variable (Bθ : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec) (v : Fin H.j → ℂ)

def gq (ξ : Cols H) : SpinVec := Bθ (ev v ξ) (ev v ξ)

def Bs : Cols H →ₗ[ℂ] Cols H →ₗ[ℂ] SpinVec :=
  Bθ.compl₁₂ (ev v) (ev v) + (Bθ.compl₁₂ (ev v) (ev v)).flip

theorem Bs_apply (a b : Cols H) : Bs Bθ v a b = Bθ (ev v a) (ev v b) + Bθ (ev v b) (ev v a) := rfl

theorem Bs_symm (a b : Cols H) : Bs Bθ v a b = Bs Bθ v b a := by
  rw [Bs_apply, Bs_apply, add_comm]

theorem gq_add (a b : Cols H) : gq Bθ v (a + b) = gq Bθ v a + gq Bθ v b + Bs Bθ v a b := by
  simp only [gq, Bs_apply, map_add, LinearMap.add_apply]; abel

theorem gq_smul (c : ℂ) (a : Cols H) : gq Bθ v (c • a) = c ^ 2 • gq Bθ v a := by
  simp only [gq, map_smul, LinearMap.smul_apply, smul_smul, sq]

theorem Bs_self (a : Cols H) : Bs Bθ v a a = (2 : ℂ) • gq Bθ v a := by
  rw [Bs_apply, two_smul]; rfl

theorem gq_add_smul (a b : Cols H) (t : ℂ) :
    gq Bθ v (a + t • b) = gq Bθ v a + t • Bs Bθ v a b + t ^ 2 • gq Bθ v b := by
  rw [gq_add, gq_smul, map_smul]; abel

theorem isPoly_gq {σ : ℂ → Cols H} (hσ : IsPoly σ) : IsPoly (fun t => gq Bθ v (σ t)) :=
  IsPoly.bilin Bθ (hσ.map (ev v)) (hσ.map (ev v))

end quad

section main

variable {H : HessianData} {M : HalfSpinModel} (hI : M.FactI)
  {Bθ : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec} (hθ2 : ∀ s, Bθ s s = 0 ↔ (s = 0 ∨ M.IsPure s))
  (v : Fin H.j → ℂ) (hν : 2 ≤ nu H M)

include hI hθ2 hν in
/-- Purity on the incidence: `g ξ = 0` whenever `n ∈ U` and `ξ ∈ R_n`. -/
theorem g_zero {n : SpinVec} (hn : NullNZ n) (hk : kerdim H M n = alpha H M) {ξ : Cols H}
    (hR : ξ ∈ Rsp H) (hK : Kfull H M n ξ = 0) : gq Bθ v ξ = 0 := by
  by_cases hξ : ξ = 0
  · simp [gq, hξ]
  have hI' : IncA H M n ξ := ⟨hn, hk, hR, hK, hξ⟩
  rw [gq, hθ2]
  by_cases hs : ev v ξ = 0
  · exact Or.inl hs
  right
  by_contra hp
  have h1 := hI (ev v ξ) hs hp
  have h2 := Submodule.finrank_mono (annS_le_ann (M := M) v ξ)
  have h3 := hI'.nu_le
  omega

include hI hθ2 hν in
theorem Bs_zero {n : SpinVec} (hn : NullNZ n) (hk : kerdim H M n = alpha H M) {ξ η : Cols H}
    (hξR : ξ ∈ Rsp H) (hξK : Kfull H M n ξ = 0) (hηR : η ∈ Rsp H) (hηK : Kfull H M n η = 0) :
    Bs Bθ v ξ η = 0 := by
  have h := gq_add Bθ v ξ η
  rw [g_zero hI hθ2 v hν hn hk hξR hξK, g_zero hI hθ2 v hν hn hk hηR hηK,
    g_zero hI hθ2 v hν hn hk ((Rsp H).add_mem hξR hηR) (by rw [map_add, hξK, hηK, add_zero])] at h
  rw [zero_add, zero_add] at h
  exact h.symm

variable (H M) in
/-- The span of the `ξ` of all good points `(n, ξ)`. -/
def Hsp : Submodule ℂ (Cols H) := Submodule.span ℂ {ξ | ∃ n, Good H M n ξ}

theorem good_mem {n : SpinVec} {ξ : Cols H} (h : Good H M n ξ) : ξ ∈ Hsp H M :=
  Submodule.subset_span ⟨n, h⟩

theorem Hsp_le : Hsp H M ≤ Rsp H := by
  rw [Hsp, Submodule.span_le]
  rintro ξ ⟨n, h⟩
  exact h.1.2.2.1

/-- If `(n, ξ)` is a good point, `R_n ⊆ Hsp`. -/
theorem Rn_le_H {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) {r : Cols H} (hr : r ∈ Rsp H)
    (hK : Kfull H M n r = 0) : r ∈ Hsp H M := by
  have hc : IsPoly (fun c : ℂ => ξ + c • r) := (isPoly_const ξ).add (isPoly_const r).id_smul
  have hfin := cof_good (M := M) (n := fun _ => n) (isPoly_const n) (fun _ => hg.1.1.2) hc
    (fun c => (Rsp H).add_mem hg.1.2.2.1 ((Rsp H).smul_mem c hr))
    (fun c => by rw [map_add, map_smul, hg.1.2.2.2.1, hK, smul_zero, add_zero]) (t₀ := 0)
    (by simpa using hg)
  obtain ⟨c, hc⟩ := exists_off (hfin.union (Set.finite_singleton 0))
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or, not_not] at hc
  have h1 := good_mem hc.1
  have h2 : r = c⁻¹ • ((ξ + c • r) - ξ) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc.2, one_smul]
  rw [h2]
  exact (Hsp H M).smul_mem _ ((Hsp H M).sub_mem h1 (good_mem hg))

include hI hθ2 hν in
/-- Tangent curves at a good point. -/
theorem tangent_step {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) {x : SpinVec}
    (hx : polar n x = 0) :
    ∃ τ₀, τ₀ ∈ Hsp H M ∧ τ₀ ∈ Rsp H ∧ Kfull H M x ξ + Kfull H M n τ₀ = 0 ∧ Bs Bθ v ξ τ₀ = 0 := by
  obtain ⟨w, hw, hwq⟩ := exists_tangent_curve hg.1.1.1 hg.1.1.2 hx
  set nc : ℂ → SpinVec := fun t => n + t • x + t ^ 2 • w t with hnc
  have hncP : IsPoly nc := ((isPoly_const n).add (isPoly_const x).id_smul).add (hw.pow_smul 2)
  have hnc0 : nc 0 = n := by simp [nc]
  have hk0 : kerdim H M (nc 0) = alpha H M := by rw [hnc0]; exact hg.1.2.1
  obtain ⟨σ, hσP, hσR, hσK, hσ0⟩ := exists_section (Rsp H) (Kfull H M) hncP 0
    (hmax_curve hwq hk0) hg.1.2.2.1 (by rw [hnc0]; exact hg.1.2.2.2.1)
  obtain ⟨τ, hτP, hτ⟩ := hσP.div_t
  rw [hσ0] at hτ
  have hfin := cof_good (M := M) hncP hwq hσP hσR hσK (t₀ := 0) (by rw [hnc0, hσ0]; exact hg)
  have hF0 := hfin.union (Set.finite_singleton 0)
  have hτsub : ∀ t, t ≠ 0 → τ t = t⁻¹ • (σ t - ξ) := by
    intro t ht
    rw [hτ t, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hτR : ∀ t, τ t ∈ Rsp H := by
    apply hτP.mem_of_cofinite
    refine (Set.finite_singleton 0).subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra h0
    exact ht (by rw [hτsub t h0]; exact (Rsp H).smul_mem _ ((Rsp H).sub_mem (hσR t) hg.1.2.2.1))
  have hτH : ∀ t, τ t ∈ Hsp H M := by
    apply hτP.mem_of_cofinite
    refine hF0.subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at ht ⊢
    by_contra hcon
    push_neg at hcon
    apply ht
    have hm : σ t - ξ ∈ Hsp H M := (Hsp H M).sub_mem (good_mem hcon.1) (good_mem hg)
    rw [hτsub t hcon.2]
    exact (Hsp H M).smul_mem _ hm
  -- order `t` of `K_{n(t)} σ(t) = 0`
  set P : ℂ → Cols H := fun t => Kfull H M x ξ + Kfull H M n (τ t) +
    t • (Kfull H M (w t) ξ + Kfull H M x (τ t)) + t ^ 2 • Kfull H M (w t) (τ t)
  have hPP : IsPoly P := (((isPoly_const _).add (hτP.map (Kfull H M n))).add
    (((hw.map ((Kfull H M).flip ξ))).add (hτP.map (Kfull H M x))).id_smul).add
      ((IsPoly.bilin (Kfull H M) hw hτP).pow_smul 2)
  have hPe : ∀ t, Kfull H M (nc t) (σ t) = t • P t := by
    intro t
    rw [hτ t]
    simp only [nc, P, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hg.1.2.2.2.1, LinearMap.flip_apply]
    module
  have hP0 : P 0 = 0 := by
    refine hPP.eq_zero_of_cofinite ((Set.finite_singleton 0).subset fun t ht => ?_) 0
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢
    by_contra h0
    apply ht
    have := hPe t
    rw [hσK t] at this
    exact (smul_eq_zero.mp this.symm).resolve_left h0
  -- order `t` of `g(σ(t)) = 0`
  set Q : ℂ → SpinVec := fun t => Bs Bθ v ξ (τ t) + t • gq Bθ v (τ t)
  have hQP : IsPoly Q := (hτP.map (Bs Bθ v ξ)).add (isPoly_gq Bθ v hτP).id_smul
  have hQe : ∀ t, gq Bθ v (σ t) = t • Q t := by
    intro t
    rw [hτ t, gq_add_smul, g_zero hI hθ2 v hν hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1]
    simp only [Q, smul_add, smul_smul, sq]; abel
  have hQ0 : Q 0 = 0 := by
    refine hQP.eq_zero_of_cofinite (hF0.subset fun t ht => ?_) 0
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at ht ⊢
    by_contra hcon
    push_neg at hcon
    apply ht
    have hgood := hcon.1
    have := hQe t
    rw [g_zero hI hθ2 v hν hgood.1.1 hgood.1.2.1 hgood.1.2.2.1 hgood.1.2.2.2.1] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hcon.2
  refine ⟨τ 0, hτH 0, hτR 0, ?_, ?_⟩
  · simpa [P] using hP0
  · simpa [Q] using hQ0

variable (H M) in
/-- `T_ξ = {ζ ∈ R : K_n ζ ∈ K_{n^⊥} ξ}`. -/
def Tsp (n : SpinVec) (ξ : Cols H) : Submodule ℂ (Cols H) :=
  (LinearMap.range (((Kfull H M).flip ξ).domRestrict (LinearMap.ker (polarB n)))).comap
    (Kfull H M n) ⊓ Rsp H

include hI hθ2 hν in
theorem Tsp_prop {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) {ζ : Cols H}
    (hζ : ζ ∈ Tsp H M n ξ) : ζ ∈ Hsp H M ∧ Bs Bθ v ξ ζ = 0 := by
  obtain ⟨⟨⟨x, hxP⟩, hx⟩, hζR⟩ := hζ
  have hxp : polar n x = 0 := by
    have : polarB n x = 0 := hxP
    rwa [polarB_apply] at this
  have hnx : polar n (-x) = 0 := by
    rw [show -x = (-1 : ℂ) • x by simp, polar_smul_r, hxp, mul_zero]
  obtain ⟨τ₀, hτH, hτR, hτK, hτB⟩ := tangent_step hI hθ2 v hν hg hnx
  have hKx : Kfull H M n ζ = Kfull H M x ξ := by
    rw [← hx]; rfl
  have hdiff : Kfull H M n (ζ - τ₀) = 0 := by
    rw [map_sub, hKx]
    rw [map_neg, LinearMap.neg_apply] at hτK
    rw [← neg_add_eq_zero.mp hτK]; abel
  have hdR : ζ - τ₀ ∈ Rsp H := (Rsp H).sub_mem hζR hτR
  have hdH := Rn_le_H hg hdR hdiff
  refine ⟨by simpa using (Hsp H M).add_mem hdH hτH, ?_⟩
  have h1 := Bs_zero hI hθ2 v hν hg.1.1 hg.1.2.1 hg.1.2.2.1 hg.1.2.2.2.1 hdR hdiff
  have : ζ = (ζ - τ₀) + τ₀ := by abel
  rw [this, map_add, h1, hτB, add_zero]

/-- `dim T_ξ ≥ α + 9 − ν`. -/
theorem Tsp_dim {n : SpinVec} {ξ : Cols H} (hg : Good H M n ξ) :
    alpha H M + 9 ≤ finrank ℂ (Tsp H M n ξ) + nu H M := by
  set P := LinearMap.ker (polarB n)
  set h := ((Kfull H M).flip ξ).domRestrict P
  set Wξ := LinearMap.range h
  -- `dim Wξ ≥ 9 − ν`
  have hker : finrank ℂ (LinearMap.ker h) ≤ nu H M := by
    have hle : (LinearMap.ker h).map P.subtype ≤ annS H M ξ := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have := Submodule.finrank_mono hle
    rw [Submodule.finrank_map_subtype_eq] at this
    exact this.trans hg.2
  have hW : finrank ℂ Wξ + finrank ℂ (LinearMap.ker h) = 9 := by
    have := LinearMap.finrank_range_add_finrank_ker h
    rwa [finrank_perp hg.1.1.1] at this
  -- `Wξ ⊆ K_n R`
  have hWle : ∀ w ∈ Wξ, ∃ y ∈ Rsp H, Kfull H M n y = w := by
    rintro _ ⟨⟨x, hxP⟩, rfl⟩
    have hp : polar n x = 0 := by
      have : polarB n x = 0 := hxP
      rwa [polarB_apply] at this
    obtain ⟨y, hy⟩ := RowsCone.tangent_lift (Kfam H M) hg.1.1.1 hg.1.1.2 (hmax H M hg.1.2.1) hp
      (ξ := ⟨ξ, hg.1.2.2.1⟩) hg.1.2.2.2.1
    exact ⟨y, y.2, hy⟩
  -- the restriction of `K_n` to `Tsp`
  set φ := (Kfull H M n).domRestrict (Tsp H M n ξ)
  have hrange : Wξ ≤ LinearMap.range φ := by
    intro w hw
    obtain ⟨y, hyR, hy⟩ := hWle w hw
    exact ⟨⟨y, ⟨show Kfull H M n y ∈ Wξ by rw [hy]; exact hw, hyR⟩⟩, hy⟩
  have hkerφ : alpha H M ≤ finrank ℂ (LinearMap.ker φ) := by
    set Kn : Submodule ℂ (Cols H) := (LinearMap.ker (Kfam H M n)).map (Rsp H).subtype
    have hKn : finrank ℂ Kn = alpha H M := by
      rw [← hg.1.2.1]; exact Submodule.finrank_map_subtype_eq _ _
    have hle : Kn ≤ (LinearMap.ker φ).map (Tsp H M n ξ).subtype := by
      rintro _ ⟨y, hy, rfl⟩
      have hy0 : Kfull H M n (y : Cols H) = 0 := hy
      refine ⟨⟨y, ⟨show Kfull H M n (y : Cols H) ∈ Wξ by rw [hy0]; exact Wξ.zero_mem, y.2⟩⟩,
        hy0, rfl⟩
    have := Submodule.finrank_mono hle
    rw [hKn, Submodule.finrank_map_subtype_eq] at this
    exact this
  have hφ := LinearMap.finrank_range_add_finrank_ker φ
  have := Submodule.finrank_mono hrange
  omega

include hI hθ2 hν in
/-- Under `ϱ + ν ≤ 10 + α`, `Bs ξ` has rank `≤ 1` on `Hsp` at every good point. -/
theorem rank_le_one (hc : rho H + nu H M ≤ 10 + alpha H M) {n : SpinVec} {ξ : Cols H}
    (hg : Good H M n ξ) : finrank ℂ ((Hsp H M).map (Bs Bθ v ξ)) ≤ 1 := by
  have hT : Tsp H M n ξ ≤ Hsp H M := fun ζ hζ => (Tsp_prop hI hθ2 v hν hg hζ).1
  have hdim := Tsp_dim hg
  have hH : finrank ℂ (Hsp H M) ≤ rho H := Submodule.finrank_mono Hsp_le
  set f := (Bs Bθ v ξ).domRestrict (Hsp H M)
  have hker : finrank ℂ (Tsp H M n ξ) ≤ finrank ℂ (LinearMap.ker f) := by
    have hle : Tsp H M n ξ ≤ (LinearMap.ker f).map (Hsp H M).subtype := by
      intro ζ hζ
      exact ⟨⟨ζ, hT hζ⟩, (Tsp_prop hI hθ2 v hν hg hζ).2, rfl⟩
    have := Submodule.finrank_mono hle
    rwa [Submodule.finrank_map_subtype_eq] at this
  have hf := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at hf
  omega

/-! ### Gluing -/

theorem line_le {S : Submodule ℂ SpinVec} (hS : finrank ℂ S ≤ 1) {u : SpinVec} (hu : u ∈ S)
    (hu0 : u ≠ 0) : S ≤ ℂ ∙ u := by
  have hle : ℂ ∙ u ≤ S := (Submodule.span_singleton_le_iff_mem u S).mpr hu
  have h1 : finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hu0
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge

theorem exists_good_of_H (ℓ : Cols H →ₗ[ℂ] SpinVec) {η : Cols H} (hη : η ∈ Hsp H M)
    (hne : ℓ η ≠ 0) : ∃ n ξ, Good H M n ξ ∧ ℓ ξ ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hne
  have : Hsp H M ≤ LinearMap.ker ℓ := by
    rw [Hsp, Submodule.span_le]
    rintro ξ ⟨n, hn⟩
    exact hcon n ξ hn
  exact this hη

/-- Two open conditions met by good points are met by one good point. -/
theorem good_gen (ℓ₁ ℓ₂ : Cols H →ₗ[ℂ] SpinVec) {na nb : SpinVec} {ξa ξb : Cols H}
    (ha : Good H M na ξa) (h1 : ℓ₁ ξa ≠ 0) (hb : Good H M nb ξb) (h2 : ℓ₂ ξb ≠ 0) :
    ∃ n ξ, Good H M n ξ ∧ ℓ₁ ξ ≠ 0 ∧ ℓ₂ ξ ≠ 0 := by
  obtain ⟨nc, hncP, hncq, hnc0, hnc1⟩ :=
    exists_curve_between ha.1.1.1 hb.1.1.1 ha.1.1.2 hb.1.1.2
  have hk0 : kerdim H M (nc 0) = alpha H M := by rw [hnc0]; exact ha.1.2.1
  have hk1 : kerdim H M (nc 1) = alpha H M := by rw [hnc1]; exact hb.1.2.1
  obtain ⟨σa, haP, haR, haK, ha0⟩ := exists_section (Rsp H) (Kfull H M) hncP 0
    (hmax_curve hncq hk0) ha.1.2.2.1 (by rw [hnc0]; exact ha.1.2.2.2.1)
  obtain ⟨σb, hbP, hbR, hbK, hb1⟩ := exists_section (Rsp H) (Kfull H M) hncP 1
    (hmax_curve hncq hk1) hb.1.2.2.1 (by rw [hnc1]; exact hb.1.2.2.2.1)
  set ξ : ℂ → Cols H := fun t => (1 - t) • σa t + t • σb t
  have hξP : IsPoly ξ := ((isPoly_scalar_iff.2 ⟨1 - X, by simp⟩).smul haP).add hbP.id_smul
  have hξR : ∀ t, ξ t ∈ Rsp H := fun t =>
    (Rsp H).add_mem ((Rsp H).smul_mem _ (haR t)) ((Rsp H).smul_mem _ (hbR t))
  have hξK : ∀ t, Kfull H M (nc t) (ξ t) = 0 := fun t => by
    simp [ξ, haK t, hbK t]
  have hξ0 : ξ 0 = ξa := by simp [ξ, ha0]
  have hξ1 : ξ 1 = ξb := by simp [ξ, hb1]
  have hf1 := cof_good (M := M) hncP hncq hξP hξR hξK (t₀ := 0) (by rw [hnc0, hξ0]; exact ha)
  have hf2 := (hξP.map ℓ₁).finite_zero (t₀ := 0) (by simpa [hξ0] using h1)
  have hf3 := (hξP.map ℓ₂).finite_zero (t₀ := 1) (by simpa [hξ1] using h2)
  obtain ⟨t, ht⟩ := exists_off ((hf1.union hf2).union hf3)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
  exact ⟨nc t, ξ t, ht.1.1, ht.1.2, ht.2⟩

include hI hθ2 hν in
/-- `Bs` maps `Hsp × Hsp` into one line. -/
theorem glue (hc : rho H + nu H M ≤ 10 + alpha H M) :
    ∃ N : SpinVec, ∀ η ∈ Hsp H M, ∀ η' ∈ Hsp H M, Bs Bθ v η η' ∈ ℂ ∙ N := by
  have extend : ∀ N : SpinVec, (∀ n ξ, Good H M n ξ → ∀ η' ∈ Hsp H M, Bs Bθ v ξ η' ∈ ℂ ∙ N) →
      ∀ η ∈ Hsp H M, ∀ η' ∈ Hsp H M, Bs Bθ v η η' ∈ ℂ ∙ N := by
    intro N hN η hη η' hη'
    have : Hsp H M ≤ (ℂ ∙ N).comap ((Bs Bθ v).flip η') := by
      rw [Hsp, Submodule.span_le]
      rintro ξ ⟨n, hn⟩
      exact hN n ξ hn η' hη'
    exact this hη
  by_cases hz : ∀ n ξ, Good H M n ξ → ∀ η ∈ Hsp H M, Bs Bθ v ξ η = 0
  · refine ⟨0, extend 0 fun n ξ hg η' hη' => ?_⟩
    rw [hz n ξ hg η' hη']; exact Submodule.zero_mem _
  push_neg at hz
  obtain ⟨n1, ξ1, hg1, η, hη, hne⟩ := hz
  refine ⟨Bs Bθ v ξ1 η, extend _ fun n2 ξ2 hg2 η' hη' => ?_⟩
  set N := Bs Bθ v ξ1 η
  have hL1 : (Hsp H M).map (Bs Bθ v ξ1) ≤ ℂ ∙ N :=
    line_le (rank_le_one hI hθ2 v hν hc hg1) ⟨η, hη, rfl⟩ hne
  by_cases hz2 : ∀ η2 ∈ Hsp H M, Bs Bθ v ξ2 η2 = 0
  · rw [hz2 η' hη']; exact Submodule.zero_mem _
  push_neg at hz2
  obtain ⟨η2, hη2, hne2⟩ := hz2
  obtain ⟨na, ξa, hga, hBa⟩ := exists_good_of_H (Bs Bθ v ξ1) hη hne
  obtain ⟨nb, ξb, hgb, hBb⟩ := exists_good_of_H (Bs Bθ v ξ2) hη2 hne2
  obtain ⟨n3, ξ3, hg3, h31, h32⟩ := good_gen (Bs Bθ v ξ1) (Bs Bθ v ξ2) hga hBa hgb hBb
  have hm31 : Bs Bθ v ξ3 ξ1 ∈ ℂ ∙ N := by
    rw [Bs_symm]; exact hL1 ⟨ξ3, good_mem hg3, rfl⟩
  have hL3 : (Hsp H M).map (Bs Bθ v ξ3) ≤ ℂ ∙ N := by
    refine (line_le (rank_le_one hI hθ2 v hν hc hg3) ⟨ξ1, good_mem hg1, rfl⟩
      (by rwa [Bs_symm])).trans ?_
    rw [Submodule.span_singleton_le_iff_mem]; exact hm31
  have hm32 : Bs Bθ v ξ2 ξ3 ∈ ℂ ∙ N := by
    rw [Bs_symm]; exact hL3 ⟨ξ2, good_mem hg2, rfl⟩
  have hL2 : (Hsp H M).map (Bs Bθ v ξ2) ≤ ℂ ∙ N := by
    refine (line_le (rank_le_one hI hθ2 v hν hc hg2) ⟨ξ3, good_mem hg3, rfl⟩ h32).trans ?_
    rw [Submodule.span_singleton_le_iff_mem]; exact hm32
  exact hL2 ⟨η', hη', rfl⟩

end main

end FiniteMemory.Twelve.Codim
