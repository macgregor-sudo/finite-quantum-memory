module

public import FiniteMemory.Twelve.CodimensionTwo.TangentSpaces

/-!
A rich good point, for step 7 of the proof of Theorem 6.9. A good point is a point of the incidence
where the annihilator has least dimension; it is rich when some `ev v` has `ev v ξ ≠ 0`
and rank `≥ 2` on `R_n`.

* `pencil`: if a space `K` of column tuples has dimension `≥ 2` and two of its columns are
  independent, then for some column functional `v` the map `ev v` has rank `≥ 2` on `K`
  (a linear space of maps of rank `≤ 1` has a common image line or a common kernel hyperplane);
* `rich`: there are `v` and a good point `(n, ξ)` with `ev v ξ ≠ 0` such that `ev v` has rank
  `≥ 2` on `R_n`. At a real point of maximal rank (♠) gives four independent columns in `R_n`;
  a null conic to a good point and polynomial kernel sections carry this to a good point.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Codim

open Polynomial Module FiniteMemory.Twelve FiniteMemory.Twelve.CodimPoly
  FiniteMemory.Twelve.CodimCurve FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.Rows
  FiniteMemory.Twelve.RowsOct FiniteMemory.Twelve.RowsSpade AlbertSequential
open scoped Matrix

section linalg

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem two_le_finrank {S : Submodule ℂ V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hx0 : x ≠ 0)
    (hxy : y ∉ ℂ ∙ x) : 2 ≤ finrank ℂ S := by
  have hlt : ℂ ∙ x < ℂ ∙ x ⊔ ℂ ∙ y := by
    refine lt_of_le_of_ne le_sup_left fun h => hxy ?_
    rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : ℂ ∙ x ⊔ ℂ ∙ y ≤ S :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hy)
  have h3 := Submodule.finrank_mono h2
  rw [finrank_span_singleton hx0] at h1
  omega

/-- A family spanning dimension `≥ 2` has two independent members. -/
theorem exists_two {ι : Type*} (c : ι → V) (h : 2 ≤ finrank ℂ (Submodule.span ℂ (Set.range c))) :
    ∃ p q, c p ≠ 0 ∧ c q ∉ ℂ ∙ c p := by
  by_contra hcon
  push_neg at hcon
  by_cases h0 : ∀ p, c p = 0
  · have : Submodule.span ℂ (Set.range c) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨p, rfl⟩; exact h0 p
    rw [this, finrank_bot] at h; omega
  push_neg at h0
  obtain ⟨p, hp⟩ := h0
  have hle : Submodule.span ℂ (Set.range c) ≤ ℂ ∙ c p := by
    rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact hcon p q hp
  have := Submodule.finrank_mono hle
  rw [finrank_span_singleton hp] at this
  omega

theorem indep_iff {x y : V} : LinearIndependent ℂ ![x, y] ↔ y ≠ 0 ∧ x ∉ ℂ ∙ y := by
  rw [linearIndependent_fin2]
  simp [Submodule.mem_span_singleton]

end linalg

section pencil

variable {H : HessianData}

theorem ev_add_v (v v' : Fin H.j → ℂ) (ξ : Cols H) : ev (v + v') ξ = ev v ξ + ev v' ξ := by
  simp [ev, add_smul, Finset.sum_add_distrib]

theorem ev_single (s : Fin H.j) (ξ : Cols H) : ev (Pi.single s 1) ξ = ξ s := by
  simp [ev, Pi.single_apply]

/-- A pencil of maps of rank `≤ 1` without common kernel has one image line. -/
theorem pencil (K : Submodule ℂ (Cols H)) (hK : 2 ≤ finrank ℂ K) {ζ1 ζ2 : Cols H} (h1 : ζ1 ∈ K)
    (h2 : ζ2 ∈ K) {s1 s2 : Fin H.j} (hw : ζ1 s1 ≠ 0) (hu : ζ2 s2 ∉ ℂ ∙ ζ1 s1) :
    ∃ v, ∃ a ∈ K, ∃ b ∈ K, ev v a ≠ 0 ∧ ev v b ∉ ℂ ∙ ev v a := by
  by_contra hcon
  push_neg at hcon
  set v0 : Fin H.j → ℂ := Pi.single s1 1
  set v1 : Fin H.j → ℂ := Pi.single s2 1
  set w := ζ1 s1
  set u := ζ2 s2
  have hw' : ev v0 ζ1 = w := ev_single _ _
  have hu' : ev v1 ζ2 = u := ev_single _ _
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; exact Submodule.zero_mem _)
  have key : ∀ x : Spinor, x ≠ 0 → w ∈ ℂ ∙ x → u ∈ ℂ ∙ x → False := by
    intro x hx hwx hux
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hwx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hux
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact hw ha.symm
    apply hu
    rw [Submodule.mem_span_singleton]
    refine ⟨b * a⁻¹, ?_⟩
    rw [← hb, ← ha, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
  set A := (ev v0).domRestrict K
  have hrange : finrank ℂ (LinearMap.range A) ≤ 1 := by
    have hle : LinearMap.range A ≤ ℂ ∙ w := by
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      have := hcon v0 ζ1 h1 b hb (by rw [hw']; exact hw)
      rwa [hw'] at this
    have := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hw] at this
  have hA := LinearMap.finrank_range_add_finrank_ker A
  have hne : LinearMap.ker A ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hA; omega
  obtain ⟨⟨ζ, hζK⟩, hζA, hζ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hA0 : ev v0 ζ = 0 := hζA
  have hζ0' : ζ ≠ 0 := fun h => hζ0 (Subtype.ext h)
  have hi : ev v1 ζ = 0 := by
    by_contra hx
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.1
      (hcon v1 ζ2 h2 ζ hζK (by rw [hu']; exact hu0))
    obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.1
      (hcon v1 ζ2 h2 ζ1 h1 (by rw [hu']; exact hu0))
    rw [hu'] at hβ hγ
    have hne : ev (v0 + v1) ζ ≠ 0 := by rw [ev_add_v, hA0, zero_add]; exact hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hcon (v0 + v1) ζ hζK ζ1 h1 hne)
    rw [ev_add_v v0 v1 ζ, ev_add_v v0 v1 ζ1, hA0, zero_add, hw', ← hβ, ← hγ] at hc
    refine key u hu0 (Submodule.mem_span_singleton.2 ⟨c * β - γ, ?_⟩)
      (Submodule.mem_span_singleton_self u)
    rw [sub_smul, mul_smul, hc]; abel
  have hii : ∀ v, ev v ζ = 0 := by
    intro v
    by_contra hx
    have line : ∀ (v' : Fin H.j → ℂ) (ζ' : Cols H), ζ' ∈ K → ev v' ζ = 0 →
        ev v' ζ' ∈ ℂ ∙ ev v ζ := by
      intro v' ζ' hζ' hv'
      have h0 := hcon v ζ hζK ζ' hζ' hx
      have h1' := hcon (v + v') ζ hζK ζ' hζ' (by rw [ev_add_v, hv', add_zero]; exact hx)
      rw [ev_add_v v v' ζ, hv', add_zero, ev_add_v v v' ζ'] at h1'
      have := Submodule.sub_mem _ h1' h0
      simpa using this
    exact key (ev v ζ) hx (by rw [← hw']; exact line v0 ζ1 h1 hA0)
      (by rw [← hu']; exact line v1 ζ2 h2 hi)
  apply hζ0'
  funext s
  show ζ s = 0
  rw [← ev_single s ζ]; exact hii _

end pencil

section rich

variable {H : HessianData} {M : HalfSpinModel}

theorem realVec_nullNZ {t : ℝ} {m : Octonion} (htm : t ^ 2 + octNormSq m = 1) :
    NullNZ (realVec t m) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 0; simp [realVec] at this
  · simp only [qform, realVec, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h8 : ∑ i : Fin 8, ((octCoord m i : ℝ) : ℂ) ^ 2 = ((octNormSq m : ℝ) : ℂ) := by
      rw [octNormSq_eq_coords]; simp [octCoord, Fin.sum_univ_succ]; ring
    rw [h8]
    have : ((t : ℂ) ^ 2 + ((octNormSq m : ℝ) : ℂ)) = 1 := by exact_mod_cast htm
    linear_combination -this

/-- A good point at which `ev v` is nonzero and has rank `≥ 2` on `R_n`. -/
theorem rich (hM : M.MatchesGamma) (hα : 2 ≤ alpha H M) :
    ∃ v n ξ, Good H M n ξ ∧ ev v ξ ≠ 0 ∧ ∃ a b, a ∈ Rsp H ∧ Kfull H M n a = 0 ∧ b ∈ Rsp H ∧
      Kfull H M n b = 0 ∧ ev v a ≠ 0 ∧ ev v b ∉ ℂ ∙ ev v a := by
  obtain ⟨t₁, m₁, htm, hk⟩ := exists_real_max H M
  have hn := realVec_nullNZ htm
  set n₁ := realVec t₁ m₁
  set K : Submodule ℂ (Cols H) := (LinearMap.ker (Kfam H M n₁)).map (Rsp H).subtype
  have hKd : finrank ℂ K = alpha H M := by
    rw [← hk]; exact Submodule.finrank_map_subtype_eq _ _
  have hmemK : ∀ ζ, ζ ∈ K ↔ ζ ∈ Rsp H ∧ Kfull H M n₁ ζ = 0 := by
    intro ζ; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hR, h0⟩; exact ⟨⟨ζ, hR⟩, h0, rfl⟩
  set ξr : Fin H.m → Cols H := fun i => xiLin H (fun a => H.β (qU t₁ m₁) (qB t₁ m₁) i a)
  have hξr : ∀ p : Fin H.m × Fin H.j, ξr p.1 p.2 = cvec H t₁ m₁ p := by
    intro p; funext k; simp [ξr, xiLin, cvec, Matrix.mul_apply]
  have hξK : ∀ i, ξr i ∈ K := by
    intro i
    rw [hmemK]
    refine ⟨⟨_, rfl⟩, ?_⟩
    funext s
    rw [Kfull_apply, hξr (i, s)]
    exact spade_mem H t₁ m₁ M hM htm (i, s)
  obtain ⟨p, q, hp, hq⟩ := exists_two (cvec H t₁ m₁) (le_trans (by norm_num) (spade_dim H t₁ m₁))
  obtain ⟨v, a0, ha0, b0, hb0, hev⟩ := pencil K (by omega) (hξK p.1) (hξK q.1)
    (s1 := p.2) (s2 := q.2) (by rwa [hξr p]) (by rwa [hξr p, hξr q])
  rw [hmemK] at ha0 hb0
  -- move to a good point
  obtain ⟨n0, ξ0, hg0⟩ := exists_good (H := H) (M := M) (by omega)
  obtain ⟨nc, hncP, hncq, hnc0, hnc1⟩ := exists_curve_between hn.1 hg0.1.1.1 hn.2 hg0.1.1.2
  have hk0 : kerdim H M (nc 0) = alpha H M := by rw [hnc0]; exact hk
  have hk1 : kerdim H M (nc 1) = alpha H M := by rw [hnc1]; exact hg0.1.2.1
  obtain ⟨σa, haP, haR, haK, ha0'⟩ := exists_section (Rsp H) (Kfull H M) hncP 0
    (hmax_curve hncq hk0) ha0.1 (by rw [hnc0]; exact ha0.2)
  obtain ⟨σb, hbP, hbR, hbK, hb0'⟩ := exists_section (Rsp H) (Kfull H M) hncP 0
    (hmax_curve hncq hk0) hb0.1 (by rw [hnc0]; exact hb0.2)
  obtain ⟨σ0, h0P, h0R, h0K, h01⟩ := exists_section (Rsp H) (Kfull H M) hncP 1
    (hmax_curve hncq hk1) hg0.1.2.2.1 (by rw [hnc1]; exact hg0.1.2.2.2.1)
  set ξ : ℂ → Cols H := fun t => (1 - t) • σa t + t • σ0 t
  have hξP : IsPoly ξ := ((isPoly_scalar_iff.2 ⟨1 - X, by simp⟩).smul haP).add h0P.id_smul
  have hξR : ∀ t, ξ t ∈ Rsp H := fun t =>
    (Rsp H).add_mem ((Rsp H).smul_mem _ (haR t)) ((Rsp H).smul_mem _ (h0R t))
  have hξK' : ∀ t, Kfull H M (nc t) (ξ t) = 0 := fun t => by simp [ξ, haK t, h0K t]
  have hξ1 : ξ 1 = ξ0 := by simp [ξ, h01]
  have hf1 := cof_good (M := M) hncP hncq hξP hξR hξK' (t₀ := 1) (by rw [hnc1, hξ1]; exact hg0)
  have hf2 := (hξP.map (ev v)).finite_zero (t₀ := 0) (by simpa [ξ, ha0'] using hev.1)
  have hind0 : LinearIndependent ℂ ![ev v b0, ev v a0] := indep_iff.2 ⟨hev.1, hev.2⟩
  set f : Fin 2 → ℂ → Spinor := ![fun t => ev v (σb t), fun t => ev v (σa t)]
  have hf3 := indep_cofinite f
    (fun b => by fin_cases b; exacts [hbP.map (ev v), haP.map (ev v)]) 0 (by
      convert hind0 using 1; funext b; fin_cases b <;> simp [f, ha0', hb0'])
  obtain ⟨t, ht⟩ := exists_off ((hf1.union hf2).union hf3)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
  have hind : LinearIndependent ℂ ![ev v (σb t), ev v (σa t)] := by
    convert ht.2 using 1; funext b; fin_cases b <;> rfl
  obtain ⟨h1, h2⟩ := indep_iff.1 hind
  exact ⟨v, nc t, ξ t, ht.1.1, ht.1.2, σa t, σb t, haR t, haK t, hbR t, hbK t, h1, h2⟩

end rich

end FiniteMemory.Twelve.Codim
