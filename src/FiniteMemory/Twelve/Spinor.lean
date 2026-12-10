module

public import FiniteMemory.Twelve.Spinor.Gamma
public import FiniteMemory.Twelve.Spinor.CommonKernel
public import FiniteMemory.Twelve.Spinor.PureLinearSpaces

/-!
Step 5 of the proof of Theorem 6.9 (spinors): the four facts about the half-spin module, as
`spinorFacts`.

The explicit intertwiner `xQF (gActF n s) = xActF (xLF n) (xPF s)`, with `xLF`, `xPF` invertible
and `xQF` injective, transports facts (i)–(iii) from the exterior model to the model
`n · s = (n₀ + γ(𝐧)) s` of the paper; here `xLF` sends `(n₀, t, m)` to
`e = (n₀ − t, m₀ + i m₁, …)`, `f = (n₀ + t, −m₀ + i m₁, …)`. Fact (iv), the bound `2^(4-m)`, holds
for every half-spin model on the 16-dimensional spinor space (`Spinor.CommonKernel`); its halving
step uses only the Clifford relation. The coordinate formulas are explicit, and Lean
checks each identity.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve Module

def xLF (n : SpinVec) : SpinVec :=
  ![n 0 - n 1,
    n 2 + Complex.I * n 3,
    n 4 + Complex.I * n 5,
    n 6 + Complex.I * n 7,
    n 8 + Complex.I * n 9,
    n 0 + n 1,
    -n 2 + Complex.I * n 3,
    -n 4 + Complex.I * n 5,
    -n 6 + Complex.I * n 7,
    -n 8 + Complex.I * n 9]
def xLiF (n : SpinVec) : SpinVec :=
  ![(1/2) * n 0 + (1/2) * n 5,
    (1/2) * n 5 + (-1/2) * n 0,
    (1/2) * n 1 + (-1/2) * n 6,
    ((-1/2)*Complex.I) * n 1 + ((-1/2)*Complex.I) * n 6,
    (1/2) * n 2 + (-1/2) * n 7,
    ((-1/2)*Complex.I) * n 2 + ((-1/2)*Complex.I) * n 7,
    (1/2) * n 3 + (-1/2) * n 8,
    ((-1/2)*Complex.I) * n 3 + ((-1/2)*Complex.I) * n 8,
    (1/2) * n 4 + (-1/2) * n 9,
    ((-1/2)*Complex.I) * n 4 + ((-1/2)*Complex.I) * n 9]
def xPF (s : Spinor) : Spinor :=
  ![s 14 + (-Complex.I) * s 15,
    s 6 + (-Complex.I) * s 7,
    -s 4 + Complex.I * s 5,
    s 2 + (-Complex.I) * s 3,
    -s 0 + Complex.I * s 1,
    s 12 + (-Complex.I) * s 13,
    -s 10 + Complex.I * s 11,
    s 8 + (-Complex.I) * s 9,
    -s 8 + (-Complex.I) * s 9,
    -s 10 + (-Complex.I) * s 11,
    -s 12 + (-Complex.I) * s 13,
    s 14 + Complex.I * s 15,
    s 6 + Complex.I * s 7,
    -s 4 + (-Complex.I) * s 5,
    s 2 + Complex.I * s 3,
    -s 0 + (-Complex.I) * s 1]
def xPiF (s : Spinor) : Spinor :=
  ![(-1/2) * s 15 + (-1/2) * s 4,
    ((1/2)*Complex.I) * s 15 + ((-1/2)*Complex.I) * s 4,
    (1/2) * s 14 + (1/2) * s 3,
    ((1/2)*Complex.I) * s 3 + ((-1/2)*Complex.I) * s 14,
    (-1/2) * s 13 + (-1/2) * s 2,
    ((1/2)*Complex.I) * s 13 + ((-1/2)*Complex.I) * s 2,
    (1/2) * s 1 + (1/2) * s 12,
    ((1/2)*Complex.I) * s 1 + ((-1/2)*Complex.I) * s 12,
    (1/2) * s 7 + (-1/2) * s 8,
    ((1/2)*Complex.I) * s 7 + ((1/2)*Complex.I) * s 8,
    (-1/2) * s 6 + (-1/2) * s 9,
    ((1/2)*Complex.I) * s 9 + ((-1/2)*Complex.I) * s 6,
    (1/2) * s 5 + (-1/2) * s 10,
    ((1/2)*Complex.I) * s 10 + ((1/2)*Complex.I) * s 5,
    (1/2) * s 0 + (1/2) * s 11,
    ((1/2)*Complex.I) * s 0 + ((-1/2)*Complex.I) * s 11]
def xQF (y : Spinor) : Spinor :=
  ![y 14 + (-Complex.I) * y 15,
    y 6 + (-Complex.I) * y 7,
    -y 4 + Complex.I * y 5,
    y 2 + (-Complex.I) * y 3,
    -y 0 + Complex.I * y 1,
    -y 6 + (-Complex.I) * y 7,
    y 4 + Complex.I * y 5,
    -y 2 + (-Complex.I) * y 3,
    y 0 + Complex.I * y 1,
    -y 12 + (-Complex.I) * y 13,
    y 10 + Complex.I * y 11,
    -y 8 + (-Complex.I) * y 9,
    y 8 + (-Complex.I) * y 9,
    y 10 + (-Complex.I) * y 11,
    y 12 + (-Complex.I) * y 13,
    y 14 + Complex.I * y 15]
def xQiF (y : Spinor) : Spinor :=
  ![(1/2) * y 8 + (-1/2) * y 4,
    ((-1/2)*Complex.I) * y 4 + ((-1/2)*Complex.I) * y 8,
    (1/2) * y 3 + (-1/2) * y 7,
    ((1/2)*Complex.I) * y 3 + ((1/2)*Complex.I) * y 7,
    (1/2) * y 6 + (-1/2) * y 2,
    ((-1/2)*Complex.I) * y 2 + ((-1/2)*Complex.I) * y 6,
    (1/2) * y 1 + (-1/2) * y 5,
    ((1/2)*Complex.I) * y 1 + ((1/2)*Complex.I) * y 5,
    (1/2) * y 12 + (-1/2) * y 11,
    ((1/2)*Complex.I) * y 11 + ((1/2)*Complex.I) * y 12,
    (1/2) * y 10 + (1/2) * y 13,
    ((1/2)*Complex.I) * y 13 + ((-1/2)*Complex.I) * y 10,
    (1/2) * y 14 + (-1/2) * y 9,
    ((1/2)*Complex.I) * y 14 + ((1/2)*Complex.I) * y 9,
    (1/2) * y 0 + (1/2) * y 15,
    ((1/2)*Complex.I) * y 0 + ((-1/2)*Complex.I) * y 15]

theorem xQiF_xQF (y : Spinor) : xQiF (xQF y) = y := by
  funext r; fin_cases r <;> simp [xQiF, xQF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)

theorem xQF_injective : Function.Injective xQF := fun a b h => by
  rw [← xQiF_xQF a, ← xQiF_xQF b, h]

theorem xQF_zero : xQF 0 = 0 := by funext r; fin_cases r <;> simp [xQF]

theorem intertwine (n : SpinVec) (s : Spinor) : xQF (gActF n s) = xActF (xLF n) (xPF s) := by
  funext r; fin_cases r <;> simp [xQF, gActF, xActF, xLF, xPF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)

def xLE : SpinVec ≃ₗ[ℂ] SpinVec where
  toFun := xLF
  invFun := xLiF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [xLF] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [xLF] <;> ring
  left_inv := fun a => by funext r; fin_cases r <;> simp [xLF, xLiF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)
  right_inv := fun a => by funext r; fin_cases r <;> simp [xLF, xLiF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)

def xPE : Spinor ≃ₗ[ℂ] Spinor where
  toFun := xPF
  invFun := xPiF
  map_add' := fun a b => by funext r; fin_cases r <;> simp [xPF] <;> ring
  map_smul' := fun c a => by funext r; fin_cases r <;> simp [xPF] <;> ring
  left_inv := fun a => by funext r; fin_cases r <;> simp [xPF, xPiF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)
  right_inv := fun a => by funext r; fin_cases r <;> simp [xPF, xPiF] <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring_nf) | (ring_nf; simp only [Complex.I_sq]; ring1)

theorem xLE_apply (n : SpinVec) : xLE n = xLF n := rfl
theorem xPE_apply (s : Spinor) : xPE s = xPF s := rfl

theorem gammaModel_ann (s : Spinor) :
    gammaModel.ann s = (xAnn (xPE s)).comap (xLE : SpinVec →ₗ[ℂ] SpinVec) := by
  ext n
  rw [Submodule.mem_comap, mem_xAnn]
  simp only [HalfSpinModel.ann, LinearMap.mem_ker, LinearMap.flip_apply, gammaModel_act, gAct_apply,
    xLE_apply, xPE_apply, LinearEquiv.coe_coe]
  constructor
  · intro h; have := intertwine n s; rw [h, xQF_zero] at this; exact this.symm
  · intro h; apply xQF_injective; rw [intertwine, xQF_zero]; exact h

theorem finrank_gammaModel_ann (s : Spinor) :
    finrank ℂ (gammaModel.ann s) = finrank ℂ (xAnn (xPE s)) := by
  rw [gammaModel_ann, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

theorem gammaModel_isPure_iff (s : Spinor) :
    gammaModel.IsPure s ↔ s ≠ 0 ∧ finrank ℂ (xAnn (xPE s)) = 5 := by
  rw [HalfSpinModel.IsPure, finrank_gammaModel_ann]

theorem xTheta_zero : xTheta 0 = 0 := by
  funext r; fin_cases r <;> simp [xTheta, xBF]

theorem one_le_finrank_xAnn {t : Spinor} (h : xTheta t ≠ 0) : 1 ≤ finrank ℂ (xAnn t) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  have := xTheta_mem_xAnn t
  rw [hb, Submodule.mem_bot] at this
  exact h this

theorem gamma_factI : gammaModel.FactI := by
  intro s hs hnp
  rw [gammaModel_isPure_iff] at hnp
  rw [finrank_gammaModel_ann]
  have ht : xPE s ≠ 0 := by simpa using hs
  obtain ⟨c1, c2⟩ := core_of_ne_zero ht
  have h5 : finrank ℂ (xAnn (xPE s)) ≠ 5 := fun h => hnp ⟨hs, h⟩
  have hθ : xTheta (xPE s) ≠ 0 := fun h => h5 (c1 h)
  have h1 := one_le_finrank_xAnn hθ
  have h2 : ¬ 2 ≤ finrank ℂ (xAnn (xPE s)) := fun h => hθ (c2 h)
  omega

/-- The quadratic map of fact (ii), pulled back to the paper's model. -/
def gBθ : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec :=
  ((xB.compl₁₂ (xPE : Spinor →ₗ[ℂ] Spinor) (xPE : Spinor →ₗ[ℂ] Spinor)).compr₂
    (xLE.symm : SpinVec →ₗ[ℂ] SpinVec))

theorem gBθ_apply (s : Spinor) : gBθ s s = xLE.symm (xTheta (xPE s)) := by
  simp [gBθ, xB_apply, xTheta]

theorem gamma_factII : gammaModel.FactII := by
  refine ⟨gBθ, fun s => ?_, fun s => ?_⟩
  · rw [gBθ_apply, gammaModel_act, gAct_apply]
    apply xQF_injective
    rw [intertwine, xQF_zero, ← xLE_apply, LinearEquiv.apply_symm_apply, ← xPE_apply]
    exact xTheta_annihil _
  · rw [gBθ_apply, LinearEquiv.map_eq_zero_iff, gammaModel_isPure_iff]
    by_cases hs : s = 0
    · subst hs; simp [xTheta_zero]
    · have ht : xPE s ≠ 0 := by simpa using hs
      obtain ⟨c1, c2⟩ := core_of_ne_zero ht
      constructor
      · intro h; exact Or.inr ⟨hs, c1 h⟩
      · rintro (h | ⟨_, h⟩)
        · exact absurd h hs
        · exact c2 (by omega)

theorem gamma_factIII : gammaModel.FactIII := by
  intro H hH
  have h1 := ext_factIII (H.map (xPE : Spinor →ₗ[ℂ] Spinor)) (by
    intro t ht
    obtain ⟨s, hsH, rfl⟩ := Submodule.mem_map.1 ht
    by_cases hs : s = 0
    · subst hs; simp [xTheta_zero]
    · have hp := (gammaModel_isPure_iff s).1 (hH s hsH hs)
      have ht : xPE s ≠ 0 := by simpa using hs
      exact (core_of_ne_zero ht).2 (by omega))
  rwa [LinearEquiv.finrank_map_eq] at h1

/-- **Step 5**: the paper's model satisfies `MatchesGamma` and facts (i)–(iv). -/
theorem spinorFacts : SpinorFacts :=
  ⟨gammaModel, gammaModel_matchesGamma, gamma_factI, gamma_factII, gamma_factIII,
    factIV_all gammaModel⟩

end FiniteMemory.Twelve.Spinor
