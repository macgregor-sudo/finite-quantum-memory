module

public import FiniteMemory.Twelve.Spinor.Exterior
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
Linear spaces of decomposable 2-vectors in `∧²ℂ⁵` have dimension at most `4`. This elementary
lemma replaces the cited bound on projective linear spaces of pure spinors (fact (iii) of step 5 of
the proof of Theorem 6.9).

Coordinates `b 0 … b 9` are `e01, e02, e03, e04, e12, e13, e14, e23, e24, e34`; `pl β = 0` is
`β ∧ β = 0`. With `ψ β = (β_ij)_{1≤i<j≤4}` and `V₀ = {v ∈ ℂ⁴ : e₀ ∧ v ∈ L}`,
`dim L ≤ dim ψ(L) + dim V₀`; `ψ(L)` is isotropic for the Klein form, so `dim ψ(L) ≤ 3`;
`β ∧ (e₀ ∧ v) = 0` gives `ψβ ∧ v = 0` for `v ∈ V₀`, which forces `ψ(L) ⊆ ⟨v ∧ w⟩` when
`v ∧ w ≠ 0`, and `ψ(L) = 0` when `V₀ = ℂ⁴`; if all `v ∧ w` vanish then `dim V₀ ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open Module

def pl (b : Fin 10 → ℂ) : Fin 5 → ℂ :=
  ![b 4 * b 9 + b 6 * b 7 - b 5 * b 8,
    b 2 * b 8 - b 1 * b 9 - b 3 * b 7,
    b 0 * b 9 + b 3 * b 5 - b 2 * b 6,
    b 1 * b 6 - b 0 * b 8 - b 3 * b 4,
    b 0 * b 7 + b 2 * b 4 - b 1 * b 5]
def plB (b c : Fin 10 → ℂ) : Fin 5 → ℂ :=
  ![(1/2) * b 4 * c 9 + (1/2) * b 6 * c 7 + (1/2) * b 7 * c 6 + (1/2) * b 9 * c 4 + (-1/2) * b 5 * c 8 + (-1/2) * b 8 * c 5,
    (1/2) * b 2 * c 8 + (1/2) * b 8 * c 2 + (-1/2) * b 1 * c 9 + (-1/2) * b 3 * c 7 + (-1/2) * b 7 * c 3 + (-1/2) * b 9 * c 1,
    (1/2) * b 0 * c 9 + (1/2) * b 3 * c 5 + (1/2) * b 5 * c 3 + (1/2) * b 9 * c 0 + (-1/2) * b 2 * c 6 + (-1/2) * b 6 * c 2,
    (1/2) * b 1 * c 6 + (1/2) * b 6 * c 1 + (-1/2) * b 0 * c 8 + (-1/2) * b 3 * c 4 + (-1/2) * b 4 * c 3 + (-1/2) * b 8 * c 0,
    (1/2) * b 0 * c 7 + (1/2) * b 2 * c 4 + (1/2) * b 4 * c 2 + (1/2) * b 7 * c 0 + (-1/2) * b 1 * c 5 + (-1/2) * b 5 * c 1]
def wv (x : Fin 6 → ℂ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![v 2 * x 4 - v 1 * x 5 - v 3 * x 3,
    v 0 * x 5 + v 3 * x 1 - v 2 * x 2,
    v 1 * x 2 - v 0 * x 4 - v 3 * x 0,
    v 0 * x 3 + v 2 * x 0 - v 1 * x 1]
def wedge (v w : Fin 4 → ℂ) : Fin 6 → ℂ :=
  ![v 0 * w 1 - v 1 * w 0,
    v 0 * w 2 - v 2 * w 0,
    v 0 * w 3 - v 3 * w 0,
    v 1 * w 2 - v 2 * w 1,
    v 1 * w 3 - v 3 * w 1,
    v 2 * w 3 - v 3 * w 2]
def klF (x y : Fin 6 → ℂ) : ℂ := (1/2) * x 0 * y 5 + (1/2) * x 2 * y 3 + (1/2) * x 3 * y 2 + (1/2) * x 5 * y 0 + (-1/2) * x 1 * y 4 + (-1/2) * x 4 * y 1

def psiF (b : Fin 10 → ℂ) : Fin 6 → ℂ := ![b 4, b 5, b 6, b 7, b 8, b 9]
def kapF (b : Fin 10 → ℂ) : Fin 4 → ℂ := ![b 0, b 1, b 2, b 3]
def embF (v : Fin 4 → ℂ) : Fin 10 → ℂ := ![v 0, v 1, v 2, v 3, 0, 0, 0, 0, 0, 0]

def psiL : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun := psiF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [psiF]
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [psiF]
def kapL : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun := kapF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [kapF]
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [kapF]
def embL : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) where
  toFun := embF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [embF]
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [embF]

theorem pl_add (b c : Fin 10 → ℂ) : pl (b + c) = pl b + pl c + (2 : ℂ) • plB b c := by
  funext r; fin_cases r <;> simp [pl, plB] <;> ring

theorem plB_iso {L : Submodule ℂ (Fin 10 → ℂ)} (h : ∀ b ∈ L, pl b = 0) :
    ∀ b ∈ L, ∀ c ∈ L, plB b c = 0 := by
  intro b hb c hc
  have e := pl_add b c
  rw [h b hb, h c hc, h (b + c) (L.add_mem hb hc), zero_add, zero_add] at e
  have : (2 : ℂ) • plB b c = 0 := e.symm
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem plB_emb (b : Fin 10 → ℂ) (v : Fin 4 → ℂ) :
    plB b (embF v) = ![0, wv (psiF b) v 0 / 2, wv (psiF b) v 1 / 2, wv (psiF b) v 2 / 2,
      wv (psiF b) v 3 / 2] := by
  funext r; fin_cases r <;> simp [plB, embF, wv, psiF] <;> ring

theorem wv_zero_of_plB {b : Fin 10 → ℂ} {v : Fin 4 → ℂ} (h : plB b (embF v) = 0) : wv (psiF b) v = 0 := by
  rw [plB_emb] at h
  funext k
  have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3; have h4 := congrFun h 4
  simp at h1 h2 h3 h4
  fin_cases k <;> simp [h1, h2, h3, h4]

theorem emb_kap {b : Fin 10 → ℂ} (h : psiF b = 0) : embF (kapF b) = b := by
  funext r
  have := fun i => congrFun h i
  simp only [psiF, Matrix.cons_val, Pi.zero_apply] at this
  fin_cases r <;> simp [embF, kapF]
  · exact (this 0).symm
  · exact (this 1).symm
  · exact (this 2).symm
  · exact (this 3).symm
  · exact (this 4).symm
  · exact (this 5).symm

theorem psi_emb (v : Fin 4 → ℂ) : psiF (embF v) = 0 := by
  funext r; fin_cases r <;> simp [psiF, embF]

theorem cross_wedge {x : Fin 6 → ℂ} {v w : Fin 4 → ℂ} (hv : wv x v = 0) (hw : wv x w = 0) :
    ∀ a b, x a * wedge v w b = x b * wedge v w a := by
  have ev := fun k => congrFun hv k
  have ew := fun k => congrFun hw k
  simp only [wv, Matrix.cons_val, Pi.zero_apply] at ev ew
  have v0 := ev 0; have v1 := ev 1; have v2 := ev 2; have v3 := ev 3
  have w0 := ew 0; have w1 := ew 1; have w2 := ew 2; have w3 := ew 3
  simp only [Matrix.cons_val] at v0 v1 v2 v3 w0 w1 w2 w3
  have r01 : x 0 * wedge v w 1 = x 1 * wedge v w 0 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 0) * v3 + (v 0) * w3
  have r02 : x 0 * wedge v w 2 = x 2 * wedge v w 0 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 0) * v2 + (-v 0) * w2
  have r03 : x 0 * wedge v w 3 = x 3 * wedge v w 0 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 1) * v3 + (v 1) * w3
  have r04 : x 0 * wedge v w 4 = x 4 * wedge v w 0 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 1) * v2 + (-v 1) * w2
  have r05 : x 0 * wedge v w 5 = x 5 * wedge v w 0 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 2) * v2 + (w 3) * v3 + (v 0) * w0 + (v 1) * w1
  have r12 : x 1 * wedge v w 2 = x 2 * wedge v w 1 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 0) * v1 + (v 0) * w1
  have r13 : x 1 * wedge v w 3 = x 3 * wedge v w 1 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 2) * v3 + (v 2) * w3
  have r14 : x 1 * wedge v w 4 = x 4 * wedge v w 1 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 1) * v1 + (-w 3) * v3 + (-v 0) * w0 + (-v 2) * w2
  have r15 : x 1 * wedge v w 5 = x 5 * wedge v w 1 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 2) * v1 + (v 2) * w1
  have r23 : x 2 * wedge v w 3 = x 3 * wedge v w 2 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 0) * v0 + (-w 3) * v3 + (-v 1) * w1 + (-v 2) * w2
  have r24 : x 2 * wedge v w 4 = x 4 * wedge v w 2 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 3) * v2 + (-v 3) * w2
  have r25 : x 2 * wedge v w 5 = x 5 * wedge v w 2 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (-w 3) * v1 + (v 3) * w1
  have r34 : x 3 * wedge v w 4 = x 4 * wedge v w 3 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 1) * v0 + (-v 1) * w0
  have r35 : x 3 * wedge v w 5 = x 5 * wedge v w 3 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 2) * v0 + (-v 2) * w0
  have r45 : x 4 * wedge v w 5 = x 5 * wedge v w 4 := by
    simp only [wedge, Matrix.cons_val]; linear_combination (w 3) * v0 + (-v 3) * w0
  intro a b
  fin_cases a <;> fin_cases b
  · rfl
  · exact r01
  · exact r02
  · exact r03
  · exact r04
  · exact r05
  · exact r01.symm
  · rfl
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r02.symm
  · exact r12.symm
  · rfl
  · exact r23
  · exact r24
  · exact r25
  · exact r03.symm
  · exact r13.symm
  · exact r23.symm
  · rfl
  · exact r34
  · exact r35
  · exact r04.symm
  · exact r14.symm
  · exact r24.symm
  · exact r34.symm
  · rfl
  · exact r45
  · exact r05.symm
  · exact r15.symm
  · exact r25.symm
  · exact r35.symm
  · exact r45.symm
  · rfl

theorem x_zero_of_wv {x : Fin 6 → ℂ} (h : ∀ j : Fin 4, wv x (Pi.single j 1) = 0) : x = 0 := by
  have h0 := fun k => congrFun (h 0) k
  have h1 := fun k => congrFun (h 1) k
  have h2 := fun k => congrFun (h 2) k
  have h3 := fun k => congrFun (h 3) k
  simp [wv, Pi.single_apply] at h0 h1 h2 h3
  funext a
  fin_cases a
  · simpa using h2 3
  · simpa using h3 1
  · simpa using h1 2
  · simpa using h0 3
  · simpa using h2 0
  · simpa using h0 1

theorem cross_of_wedge {v w : Fin 4 → ℂ} (h : wedge v w = 0) : ∀ i j, w i * v j = w j * v i := by
  have e := fun k => congrFun h k
  simp only [wedge, Matrix.cons_val, Pi.zero_apply] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  simp only [Matrix.cons_val] at e0 e1 e2 e3 e4 e5
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · show w 0 * v 1 = w 1 * v 0; linear_combination -e0
  · show w 0 * v 2 = w 2 * v 0; linear_combination -e1
  · show w 0 * v 3 = w 3 * v 0; linear_combination -e2
  · show w 1 * v 0 = w 0 * v 1; linear_combination e0
  · rfl
  · show w 1 * v 2 = w 2 * v 1; linear_combination -e3
  · show w 1 * v 3 = w 3 * v 1; linear_combination -e4
  · show w 2 * v 0 = w 0 * v 2; linear_combination e1
  · show w 2 * v 1 = w 1 * v 2; linear_combination e3
  · rfl
  · show w 2 * v 3 = w 3 * v 2; linear_combination -e5
  · show w 3 * v 0 = w 0 * v 3; linear_combination e2
  · show w 3 * v 1 = w 1 * v 3; linear_combination e4
  · show w 3 * v 2 = w 2 * v 3; linear_combination e5
  · rfl

/-- The Klein form on `∧²ℂ⁴`. -/
def klB : LinearMap.BilinForm ℂ (Fin 6 → ℂ) :=
  LinearMap.mk₂ ℂ klF
    (fun a b c => by simp [klF]; ring) (fun r a b => by simp [klF]; ring)
    (fun a b c => by simp [klF]; ring) (fun r a b => by simp [klF]; ring)

theorem klB_apply (x y : Fin 6 → ℂ) : klB x y = klF x y := rfl

theorem klB_nondeg : klB.Nondegenerate := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · funext i
    have h := fun j => hm (Pi.single j 1)
    simp only [klB_apply, klF] at h
    fin_cases i
    · simpa [Pi.single_apply] using h 5
    · simpa [Pi.single_apply] using h 4
    · simpa [Pi.single_apply] using h 3
    · simpa [Pi.single_apply] using h 2
    · simpa [Pi.single_apply] using h 1
    · simpa [Pi.single_apply] using h 0
  · funext i
    have h := fun j => hm (Pi.single j 1)
    simp only [klB_apply, klF] at h
    fin_cases i
    · simpa [Pi.single_apply] using h 5
    · simpa [Pi.single_apply] using h 4
    · simpa [Pi.single_apply] using h 3
    · simpa [Pi.single_apply] using h 2
    · simpa [Pi.single_apply] using h 1
    · simpa [Pi.single_apply] using h 0

theorem klF_psi (b c : Fin 10 → ℂ) : klF (psiF b) (psiF c) = plB b c 0 := by
  simp [klF, psiF, plB] <;> ring

theorem finrank_le_three_of_klein (M : Submodule ℂ (Fin 6 → ℂ))
    (hM : ∀ x ∈ M, ∀ y ∈ M, klF x y = 0) : finrank ℂ M ≤ 3 := by
  have hle : M ≤ LinearMap.BilinForm.orthogonal klB M := fun m hm =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by rw [klB_apply]; exact hM n hn m hm
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal klB_nondeg M
  have h3 : finrank ℂ (Fin 6 → ℂ) = 6 := by simp
  omega

/-- A linear space of decomposable 2-vectors in `∧²ℂ⁵` has dimension at most `4`. -/
theorem plucker_bound (L : Submodule ℂ (Fin 10 → ℂ)) (h : ∀ b ∈ L, pl b = 0) :
    finrank ℂ L ≤ 4 := by
  have iso := plB_iso h
  set M := L.map psiL with hMdef
  set V := L.comap embL with hVdef
  have memM : ∀ x ∈ M, ∃ b ∈ L, psiF b = x := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hx; exact ⟨b, hb, rfl⟩
  have memV : ∀ v ∈ V, embF v ∈ L := fun v hv => Submodule.mem_comap.1 hv
  -- Klein bound
  have hA : finrank ℂ M ≤ 3 := by
    apply finrank_le_three_of_klein
    intro x hx y hy
    obtain ⟨b, hb, rfl⟩ := memM x hx
    obtain ⟨c, hc, rfl⟩ := memM y hy
    rw [klF_psi, iso b hb c hc]; rfl
  -- rank bound
  have hrank : finrank ℂ L ≤ finrank ℂ M + finrank ℂ V := by
    set φ := psiL ∘ₗ L.subtype
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hr : LinearMap.range φ = M := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hr] at h1
    set g := kapL ∘ₗ L.subtype ∘ₗ (LinearMap.ker φ).subtype
    have hg : Function.Injective g := by
      rintro ⟨⟨b, hbL⟩, hbk⟩ ⟨⟨c, hcL⟩, hck⟩ hbc
      have hpb : psiF b = 0 := hbk
      have hpc : psiF c = 0 := hck
      have hk : kapF b = kapF c := hbc
      have : b = c := by rw [← emb_kap hpb, ← emb_kap hpc, hk]
      subst this; rfl
    have hgr : LinearMap.range g ≤ V := by
      rintro _ ⟨⟨⟨b, hbL⟩, hbk⟩, rfl⟩
      have hpsi : psiF b = 0 := hbk
      show embF (kapF b) ∈ L
      rw [emb_kap hpsi]; exact hbL
    have h2 := LinearMap.finrank_range_of_inj hg
    have h3 := Submodule.finrank_mono hgr
    omega
  have hB : ∀ x ∈ M, ∀ v ∈ V, wv x v = 0 := by
    intro x hx v hv
    obtain ⟨b, hb, rfl⟩ := memM x hx
    exact wv_zero_of_plB (iso b hb _ (memV v hv))
  have hV4 : finrank ℂ V ≤ 4 := by
    have := Submodule.finrank_le V; simpa using this
  by_cases hW : ∃ v ∈ V, ∃ w ∈ V, wedge v w ≠ 0
  · obtain ⟨v, hv, w, hw, hvw⟩ := hW
    have hM1 : finrank ℂ M ≤ 1 := by
      have hle : M ≤ ℂ ∙ wedge v w := by
        intro x hx
        obtain ⟨c, hc⟩ := exists_smul_of_cross hvw (cross_wedge (hB x hx v hv) (hB x hx w hw))
        rw [Submodule.mem_span_singleton]; exact ⟨c, hc.symm⟩
      exact (Submodule.finrank_mono hle).trans
        ((finrank_span_le_card ({_} : Set (Fin 6 → ℂ))).trans (by simp))
    by_cases hV : finrank ℂ V = 4
    · have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hV)
      have hM0 : M = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact x_zero_of_wv fun j => hB x hx _ (htop ▸ Submodule.mem_top)
      rw [hM0, finrank_bot] at hrank
      omega
    · omega
  · push Not at hW
    have hV1 : finrank ℂ V ≤ 1 := by
      by_cases hVb : V = ⊥
      · rw [hVb, finrank_bot]; omega
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVb
      have hle : V ≤ ℂ ∙ v := by
        intro w hw
        obtain ⟨c, hc⟩ := exists_smul_of_cross hv0 (cross_of_wedge (hW v hv w hw))
        rw [Submodule.mem_span_singleton]; exact ⟨c, hc.symm⟩
      exact (Submodule.finrank_mono hle).trans
        ((finrank_span_le_card ({_} : Set (Fin 4 → ℂ))).trans (by simp))
    omega

end FiniteMemory.Twelve.Spinor
