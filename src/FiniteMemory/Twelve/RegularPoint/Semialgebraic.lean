module

public import FiniteMemory.Twelve.Defs
public import NativeCayleyChart
public import FiniteMemory.Twelve.Vendor.SemialgebraicRegularity
public import Mathlib.FieldTheory.IsRealClosed.Real
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-!
Step 2 of the proof of Theorem 6.9, part 1: a semialgebraic psd section of a lift over the
atom chart, analytic on a nonempty open set of chart parameters.

The set of pairs `(t, X)` (chart parameter `t ∈ ℝ¹⁶`, `X` psd in the slice with `χ X` the atom
`atomChart t`) is semialgebraic. Semialgebraic choice gives a section, and generic analyticity
of semialgebraic functions gives a nonempty open set where it is analytic. Both results are taken
from the included PaperLib files under `FiniteMemory/Twelve/Vendor/`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.RegularAux

open AlbertSequential TauCeti MvPolynomial
open scoped Matrix ComplexOrder

/-! ### Polynomial functions and maps on coordinate spaces -/

section Poly

variable {ι : Type*}

/-- A real function on `ι → ℝ` given by a polynomial. -/
def IsPolyFun (g : (ι → ℝ) → ℝ) : Prop := ∃ p : MvPolynomial ι ℝ, ∀ x, g x = eval x p

namespace IsPolyFun

theorem const (c : ℝ) : IsPolyFun (fun _ : ι → ℝ => c) := ⟨C c, fun x => by simp⟩

theorem coord (i : ι) : IsPolyFun (fun x : ι → ℝ => x i) := ⟨X i, fun x => by simp⟩

theorem add {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem mul {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem congr {f g : (ι → ℝ) → ℝ} (hf : IsPolyFun f) (h : ∀ x, f x = g x) : IsPolyFun g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun x => by rw [← h, hp]⟩

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℝ} (h : ∀ i, IsPolyFun (f i)) :
    IsPolyFun (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a s ha ih =>
    exact ((h a).add ih).congr fun x => by rw [Finset.sum_insert ha]

theorem linear [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] ℝ) : IsPolyFun (fun x => L x) := by
  classical
  refine ⟨∑ j : ι, C (L (Pi.single j 1)) * X j, fun x => ?_⟩
  have hx : x = ∑ j : ι, x j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, mul_comm]

end IsPolyFun

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A vector-valued function whose composition with every linear functional is polynomial. -/
def IsPolyMap (h : (ι → ℝ) → E) : Prop := ∀ ℓ : E →ₗ[ℝ] ℝ, IsPolyFun (fun x => ℓ (h x))

namespace IsPolyMap

theorem comp_linear {h : (ι → ℝ) → E} (hh : IsPolyMap h) (A : E →ₗ[ℝ] F) :
    IsPolyMap (fun x => A (h x)) := fun ℓ => hh (ℓ ∘ₗ A)

theorem of_linear [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] E) : IsPolyMap (fun x => L x) :=
  fun ℓ => IsPolyFun.linear (ℓ ∘ₗ L)

theorem const (c : E) : IsPolyMap (fun _ : ι → ℝ => c) := fun ℓ => IsPolyFun.const (ℓ c)

theorem add {f g : (ι → ℝ) → E} (hf : IsPolyMap f) (hg : IsPolyMap g) :
    IsPolyMap (fun x => f x + g x) := fun ℓ =>
  ((hf ℓ).add (hg ℓ)).congr fun x => by simp

theorem sub {f g : (ι → ℝ) → E} (hf : IsPolyMap f) (hg : IsPolyMap g) :
    IsPolyMap (fun x => f x - g x) := fun ℓ =>
  ((hf ℓ).add ((hg ℓ).mul (IsPolyFun.const (-1)))).congr fun x => by simp; ring

theorem congr {f g : (ι → ℝ) → E} (hf : IsPolyMap f) (h : ∀ x, f x = g x) : IsPolyMap g := by
  have : f = g := funext h
  exact this ▸ hf

theorem of_real {g : (ι → ℝ) → ℝ} (hg : IsPolyFun g) : IsPolyMap g := fun ℓ =>
  (hg.mul (IsPolyFun.const (ℓ 1))).congr fun x => by
    rw [show g x = g x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
    simp

theorem to_real {g : (ι → ℝ) → ℝ} (hg : IsPolyMap g) : IsPolyFun g := hg LinearMap.id

/-- Bilinear images of polynomial maps are polynomial. -/
theorem bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {f₁ : (ι → ℝ) → E} {f₂ : (ι → ℝ) → F} (h₁ : IsPolyMap f₁) (h₂ : IsPolyMap f₂) :
    IsPolyMap (fun x => B (f₁ x) (f₂ x)) := by
  intro ℓ
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  have key : ∀ x, ℓ (B (f₁ x) (f₂ x)) =
      ∑ a, ∑ b, (bE.coord a (f₁ x) * bF.coord b (f₂ x)) * ℓ (B (bE a) (bF b)) := by
    intro x
    conv_lhs => rw [← bE.sum_repr (f₁ x), ← bF.sum_repr (f₂ x)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hp : IsPolyFun (fun x => ∑ a, ∑ b,
      (bE.coord a (f₁ x) * bF.coord b (f₂ x)) * ℓ (B (bE a) (bF b))) :=
    IsPolyFun.sum _ fun a => IsPolyFun.sum _ fun b =>
      ((h₁ (bE.coord a)).mul (h₂ (bF.coord b))).mul (IsPolyFun.const _)
  exact hp.congr fun x => (key x).symm

theorem smul [FiniteDimensional ℝ E] {s : (ι → ℝ) → ℝ} {h : (ι → ℝ) → E} (hs : IsPolyFun s)
    (hh : IsPolyMap h) : IsPolyMap (fun x => s x • h x) :=
  (bilin (LinearMap.lsmul ℝ E) (of_real hs) hh).congr fun x => by simp

theorem prod {f₁ : (ι → ℝ) → E} {f₂ : (ι → ℝ) → F} (h₁ : IsPolyMap f₁) (h₂ : IsPolyMap f₂) :
    IsPolyMap (fun x => (f₁ x, f₂ x)) := fun ℓ =>
  ((h₁ (ℓ ∘ₗ LinearMap.inl ℝ E F)).add (h₂ (ℓ ∘ₗ LinearMap.inr ℝ E F))).congr fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem pi {κ : Type*} [Fintype κ] [DecidableEq κ] {f : (ι → ℝ) → κ → E}
    (h : ∀ i, IsPolyMap (fun x => f x i)) : IsPolyMap f := fun ℓ =>
  (IsPolyFun.sum Finset.univ fun i => h i (ℓ ∘ₗ LinearMap.single ℝ (fun _ => E) i)).congr
    fun x => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
      rw [← map_sum, Finset.univ_sum_single]

/-- The zero set of a polynomial map into a finite-dimensional space is semialgebraic. -/
theorem isSemialgebraic_zero [FiniteDimensional ℝ E] {h : (ι → ℝ) → E} (hh : IsPolyMap h) :
    IsSemialgebraic {x | h x = 0} := by
  let b := Module.finBasis ℝ E
  have hset : {x | h x = 0} = ⋂ a, {x | b.coord a (h x) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx a
      simp [hx]
    · intro hx
      exact b.ext_elem fun a => by simpa using hx a
  rw [hset]
  refine IsSemialgebraic.iInter fun a => ?_
  obtain ⟨p, hp⟩ := hh (b.coord a)
  have : {x : ι → ℝ | b.coord a (h x) = 0} = {x | eval x p = 0} := by
    ext x
    simp [hp]
  rw [this]
  exact isSemialgebraic_eval_eq_zero p

end IsPolyMap

end Poly


/-! ### Octonion operations as linear and bilinear maps -/

section Oct

/-- Octonion conjugation as a real-linear map. -/
def octConjL : Octonion →ₗ[ℝ] Octonion where
  toFun := octonionConj
  map_add' := octonionConj_add
  map_smul' := octonionConj_smul

/-- Octonion multiplication as a real-bilinear map. -/
def octMulB : Octonion →ₗ[ℝ] Octonion →ₗ[ℝ] Octonion :=
  LinearMap.mk₂ ℝ octonionMul octonionMul_add_left octonionMul_smul_left octonionMul_add_right
    octonionMul_smul_right

/-- The real part as a linear functional. -/
def octRealL : Octonion →ₗ[ℝ] ℝ :=
  (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) ∘ₗ
    (LinearMap.fst ℝ (Quaternion ℝ) (Quaternion ℝ) : (Quaternion ℝ × Quaternion ℝ) →ₗ[ℝ] _)

variable {ι : Type*}

theorem IsPolyMap.conj_oct {h : (ι → ℝ) → Octonion} (hh : IsPolyMap h) :
    IsPolyMap (fun x => octonionConj (h x)) := hh.comp_linear octConjL

theorem IsPolyMap.mul_oct {h₁ h₂ : (ι → ℝ) → Octonion} (h₁p : IsPolyMap h₁) (h₂p : IsPolyMap h₂) :
    IsPolyMap (fun x => octonionMul (h₁ x) (h₂ x)) := h₁p.bilin octMulB h₂p

theorem IsPolyMap.normSq_oct {h : (ι → ℝ) → Octonion} (hh : IsPolyMap h) :
    IsPolyFun (fun x => octNormSq (h x)) :=
  ((hh.mul_oct hh.conj_oct).comp_linear octRealL).to_real.congr fun _ => rfl

theorem IsPolyMap.vec3 {E : Type*} [AddCommGroup E] [Module ℝ E] {a b c : (ι → ℝ) → E} (ha : IsPolyMap a) (hb : IsPolyMap b)
    (hc : IsPolyMap c) : IsPolyMap (fun x => ![a x, b x, c x]) :=
  IsPolyMap.pi fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

end Oct

/-! ### The atom chart as a quotient of polynomials -/

section Chart

theorem finrank_chartSpace : Module.finrank ℝ ChartSpace = 16 := by
  simp [ChartSpace, Module.finrank_prod, Quaternion.finrank_eq_four]

/-- Linear coordinates `ℝ¹⁶ ≃ ChartSpace`. -/
def e16 : (Fin 16 → ℝ) ≃ₗ[ℝ] ChartSpace :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_chartSpace]; simp)

/-- The numerator `vv*` of the atom chart, `v = (1, x, y)`. -/
def atomNum (z : ChartSpace) : Albert := octDyad ![octonionScalar 1, toOct z.1, toOct z.2]

/-- The denominator `|v|² = 1 + |x|² + |y|²` of the atom chart. -/
def atomDen (z : ChartSpace) : ℝ := 1 + octNormSq (toOct z.1) + octNormSq (toOct z.2)

theorem atomChart_eq (z : ChartSpace) : atomChart z = (atomDen z)⁻¹ • atomNum z := rfl

theorem atomDen_pos (z : ChartSpace) : 0 < atomDen z := by
  unfold atomDen
  have := octNormSq_nonneg (toOct z.1)
  have := octNormSq_nonneg (toOct z.2)
  linarith

theorem atomDen_smul_atomChart (z : ChartSpace) : atomDen z • atomChart z = atomNum z := by
  rw [atomChart_eq, smul_smul, mul_inv_cancel₀ (atomDen_pos z).ne', one_smul]

/-- The atom chart of `Defs` is the affine atom embedding of `NativeCayleyChart`. -/
theorem atomChart_eq_affine (z : ChartSpace) :
    atomChart z = NativeCayley.affineAtomEmbedding (toOctPair z) := by
  unfold atomChart NativeCayley.affineAtomEmbedding
  rw [WindowProbability.chartDyad_trace]
  rfl

theorem isAtom_atomChart (z : ChartSpace) : IsAtom (atomChart z) := by
  rw [atomChart_eq_affine]
  exact NativeCayley.isAtom_affineAtomEmbedding _

theorem atomChart_mem_cone (z : ChartSpace) : atomChart z ∈ AlbertCone :=
  ⟨atomChart z, (isAtom_atomChart z).1.symm⟩

/-- `Albert` is the product `(Fin 3 → ℝ) × (Fin 3 → 𝕆)` as a real vector space. -/
def albertProd : ((Fin 3 → ℝ) × (Fin 3 → Octonion)) ≃ₗ[ℝ] Albert := LinearEquiv.refl ℝ _

variable {ι : Type*}

theorem IsPolyMap.atomNum_poly {h : (ι → ℝ) → ChartSpace} (hh : IsPolyMap h) :
    IsPolyMap (fun x => atomNum (h x)) := by
  have h1 : IsPolyMap (fun x => toOct (h x).1) :=
    hh.comp_linear (LinearMap.fst ℝ _ _)
  have h2 : IsPolyMap (fun x => toOct (h x).2) :=
    hh.comp_linear (LinearMap.snd ℝ _ _)
  have h0 : IsPolyMap (fun _ : ι → ℝ => octonionScalar 1) := IsPolyMap.const _
  have hR : IsPolyMap (fun x => ![octNormSq (octonionScalar 1), octNormSq (toOct (h x).1),
      octNormSq (toOct (h x).2)]) :=
    IsPolyMap.vec3 (IsPolyMap.const _) (IsPolyMap.of_real h1.normSq_oct)
      (IsPolyMap.of_real h2.normSq_oct)
  have hO : IsPolyMap (fun x => ![octonionMul (octonionScalar 1) (octonionConj (toOct (h x).1)),
      octonionMul (octonionScalar 1) (octonionConj (toOct (h x).2)),
      octonionMul (toOct (h x).1) (octonionConj (toOct (h x).2))]) :=
    IsPolyMap.vec3 (h0.mul_oct h1.conj_oct) (h0.mul_oct h2.conj_oct) (h1.mul_oct h2.conj_oct)
  refine ((hR.prod hO).comp_linear albertProd.toLinearMap).congr fun x => ?_
  change albertProd _ = _
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

theorem IsPolyMap.atomDen_poly {h : (ι → ℝ) → ChartSpace} (hh : IsPolyMap h) :
    IsPolyFun (fun x => atomDen (h x)) := by
  have h1 : IsPolyMap (fun x => toOct (h x).1) :=
    hh.comp_linear (LinearMap.fst ℝ _ _)
  have h2 : IsPolyMap (fun x => toOct (h x).2) :=
    hh.comp_linear (LinearMap.snd ℝ _ _)
  exact (((IsPolyFun.const 1).add h1.normSq_oct).add h2.normSq_oct).congr fun _ => rfl

end Chart


/-! ### The semialgebraic set of psd preimages of chart atoms, and its section -/

section Section

open RealAlgebraic

variable {k : ℕ}

/-- Matrix coordinates. -/
abbrev MatCoord (k : ℕ) := Fin k × Fin k ⊕ Fin k × Fin k

/-- A linear extension `Matrix → Albert` of the lift's projection. -/
theorem exists_projExt (L : ComplexPsdLift k) :
    ∃ P : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Albert, ∀ X : L.slice, P X = L.projection X := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L.slice
  exact ⟨L.projection ∘ₗ L.slice.projectionOnto q hq, fun X => by
    simp [Submodule.projectionOnto_apply_left]⟩

/-- The relation `{(t, X) : X psd in the slice, χ X = atomChart (e16 t)}` in coordinates. -/
def fiberSet (L : ComplexPsdLift k) (P : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Albert) :
    Set (Fin 16 ⊕ MatCoord k → ℝ) :=
  {w | w ∘ Sum.inr ∈ complexMatToReal k '' {A | A.PosSemidef}} ∩
    {w | L.slice.mkQ ((complexMatToReal k).symm (w ∘ Sum.inr)) = 0} ∩
    {w | atomDen (e16 (w ∘ Sum.inl)) • P ((complexMatToReal k).symm (w ∘ Sum.inr)) -
      atomNum (e16 (w ∘ Sum.inl)) = 0}

theorem isSemialgebraic_fiberSet (L : ComplexPsdLift k)
    (P : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Albert) : IsSemialgebraic (fiberSet L P) := by
  have hinr : IsPolyMap (fun w : Fin 16 ⊕ MatCoord k → ℝ => (complexMatToReal k).symm
      (w ∘ Sum.inr)) :=
    (IsPolyMap.of_linear (LinearMap.funLeft ℝ ℝ (Sum.inr : MatCoord k → _))).comp_linear
      (complexMatToReal k).symm.toLinearMap
  have hinl : IsPolyMap (fun w : Fin 16 ⊕ MatCoord k → ℝ => e16 (w ∘ Sum.inl)) :=
    (IsPolyMap.of_linear (LinearMap.funLeft ℝ ℝ (Sum.inl : Fin 16 → _))).comp_linear
      e16.toLinearMap
  refine (IsSemialgebraic.inter (IsSemialgebraic.inter ?_ ?_) ?_)
  · exact (isSemialgebraic_posSemidef_complex k).preimage_comp Sum.inr
  · exact (hinr.comp_linear L.slice.mkQ).isSemialgebraic_zero
  · exact (((hinr.comp_linear P).smul hinl.atomDen_poly).sub hinl.atomNum_poly).isSemialgebraic_zero

theorem mem_fiberSet_iff (L : ComplexPsdLift k) (P : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Albert)
    (hP : ∀ X : L.slice, P X = L.projection X) (t : Fin 16 → ℝ) (y : MatCoord k → ℝ) :
    Sum.elim t y ∈ fiberSet L P ↔
      ∃ h : (complexMatToReal k).symm y ∈ L.slice, ((complexMatToReal k).symm y).PosSemidef ∧
        L.projection ⟨_, h⟩ = atomChart (e16 t) := by
  simp only [fiberSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_comp_inl,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨A, hA, hAy⟩, hmem⟩, heq⟩
    refine ⟨hmem, ?_, ?_⟩
    · rw [← hAy, LinearEquiv.symm_apply_apply]; exact hA
    · rw [← hP ⟨_, hmem⟩]
      have h := congrArg (fun a => (atomDen (e16 t))⁻¹ • a) heq
      simp only [smul_smul, inv_mul_cancel₀ (atomDen_pos _).ne', one_smul] at h
      exact h.trans (atomChart_eq _).symm
  · rintro ⟨hmem, hpsd, heq⟩
    refine ⟨⟨⟨_, hpsd, by simp⟩, hmem⟩, ?_⟩
    rw [show (complexMatToReal k).symm y = ((⟨_, hmem⟩ : L.slice) : Matrix (Fin k) (Fin k) ℂ)
      from rfl, hP, heq, atomDen_smul_atomChart]

/-- A section `t ↦ X(t)` over all chart parameters, semialgebraic. -/
theorem exists_semialgebraic_section (L : ComplexPsdLift k) :
    ∃ f : (Fin 16 → ℝ) → (MatCoord k → ℝ), IsSemialgebraicMap f ∧ ∀ t,
      ∃ h : (complexMatToReal k).symm (f t) ∈ L.slice,
        ((complexMatToReal k).symm (f t)).PosSemidef ∧
        L.projection ⟨_, h⟩ = atomChart (e16 t) := by
  obtain ⟨P, hP⟩ := exists_projExt L
  obtain ⟨f, hf, hmem⟩ := exists_section_isSemialgebraicOn (isSemialgebraic_fiberSet L P)
  have hdom : (fun z : Fin 16 ⊕ MatCoord k → ℝ => z ∘ Sum.inl) '' fiberSet L P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    have hcone : atomChart (e16 t) ∈ L.projection '' {X : L.slice | Matrix.PosSemidef (X : Matrix (Fin k) (Fin k) ℂ)} := by
      rw [L.image_psd]; exact atomChart_mem_cone (e16 t)
    obtain ⟨X, hX, hXp⟩ := hcone
    refine ⟨Sum.elim t (complexMatToReal k X), ?_, Sum.elim_comp_inl _ _⟩
    rw [mem_fiberSet_iff L P hP]
    refine ⟨by simp, by simpa using hX, ?_⟩
    simpa using hXp
  rw [hdom] at hf hmem
  exact ⟨f, isSemialgebraicOn_univ.mp hf, fun t =>
    (mem_fiberSet_iff L P hP t (f t)).mp (hmem t (Set.mem_univ t))⟩


/-- **Generic smoothness of the section.** On a nonempty open set of chart parameters there is a
psd section of the lift, differentiable at every point of the set (indeed analytic). -/
theorem exists_open_section (L : ComplexPsdLift k) :
    ∃ V : Set ChartSpace, IsOpen V ∧ V.Nonempty ∧
      ∃ X : ChartSpace → Matrix (Fin k) (Fin k) ℂ,
        (∀ z ∈ V, ∃ h : X z ∈ L.slice, (X z).PosSemidef ∧ L.projection ⟨X z, h⟩ = atomChart z) ∧
        ∀ z ∈ V, DifferentiableAt ℝ (fun w => (X w : Fin k → Fin k → ℂ)) z := by
  obtain ⟨f, hf, hsec⟩ := exists_semialgebraic_section L
  have hcoord : ∀ i, IsSemialgebraicMap (fun x (_ : Unit) => f x i) := fun i =>
    isSemialgebraicOn_univ.mp ((isSemialgebraicOn_pi_iff.mp (isSemialgebraicOn_univ.mpr hf)).2 i)
  obtain ⟨V0, hV0o, ⟨t0, ht0⟩, -, hreg⟩ :=
    exists_open_nonempty_forall_analyticOnNhd (f := fun i x => f x i) hcoord isOpen_univ
      Set.univ_nonempty
  let E : ChartSpace →L[ℝ] (Fin 16 → ℝ) := LinearMap.toContinuousLinearMap e16.symm.toLinearMap
  have hE : ∀ z, E z = e16.symm z := fun _ => rfl
  refine ⟨E ⁻¹' V0, hV0o.preimage E.continuous, ⟨e16 t0, by simpa [hE] using ht0⟩,
    fun z => (complexMatToReal k).symm (f (e16.symm z)), fun z _ => ?_, fun z hz => ?_⟩
  · obtain ⟨h, hpsd, hproj⟩ := hsec (e16.symm z)
    exact ⟨h, hpsd, by rw [hproj, LinearEquiv.apply_symm_apply]⟩
  · have hd : ∀ i, DifferentiableAt ℝ (fun w => f (E w) i) z := fun i =>
      (((hreg i).2.2.differentiableOn (by simp)).differentiableAt
        (hV0o.mem_nhds hz)).comp z E.differentiableAt
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    have h1 := Complex.ofRealCLM.differentiableAt.comp z (hd (.inl (a, b)))
    have h2 := (Complex.ofRealCLM.differentiableAt.comp z (hd (.inr (a, b)))).mul_const Complex.I
    convert h1.add h2 using 1
    funext w
    simp [hE, complexMatToReal_symm_apply]

end Section

end FiniteMemory.Twelve.RegularAux
