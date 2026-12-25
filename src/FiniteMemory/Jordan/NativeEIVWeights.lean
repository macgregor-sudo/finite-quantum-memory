module

public import FiniteMemory.Jordan.NativeEIV
public import FiniteMemory.Jordan.EIVFundamentalWeights

@[expose] public section

noncomputable section

namespace FiniteMemory.Jordan.Native

open LieAlgebra Module
open scoped TensorProduct

local notation "𝔤C" => ℂ ⊗[ℝ] data.reducedStructureLie
local notation "α" => EuclideanJordanData.Frame.differenceWeight (0 : Fin 3) 1
local notation "γ" => EuclideanJordanData.Frame.differenceWeight (1 : Fin 3) 2

local instance : IsKilling ℂ 𝔤C := by
  let : IsSimple ℂ 𝔤C := isSimple_complexified_reducedStructureLie
  infer_instance

private def restrictToSplit {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ι : SplitDiagonal 3 → H) : Dual ℂ H →ₗ[ℂ] (SplitDiagonal 3 → ℂ) where
  toFun μ a := μ (ι a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictedFundamentals_apply (a : SplitDiagonal 3) :
    EIV.leftRestrictedFundamental (K := ℂ) (fun x => (α x : ℂ)) (fun x => (γ x : ℂ)) a =
      (a.val 0 : ℂ) ∧
    EIV.rightRestrictedFundamental (K := ℂ) (fun x => (α x : ℂ)) (fun x => (γ x : ℂ)) a =
      ((a.val 0 + a.val 1 : ℝ) : ℂ) := by
  have hsum : ∑ i, a.val i = 0 := a.property
  rw [Fin.sum_univ_three] at hsum
  have htrace : (a.val 0 : ℂ) + (a.val 1 : ℂ) + (a.val 2 : ℂ) = 0 := by exact_mod_cast hsum
  simp only [EIV.leftRestrictedFundamental, EIV.rightRestrictedFundamental,
    EuclideanJordanData.Frame.differenceWeight, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, Submodule.subtype_apply, Pi.add_apply, Pi.smul_apply,
    Complex.ofReal_sub, Complex.ofReal_add, smul_eq_mul]
  constructor
  · linear_combination -htrace / 3
  · linear_combination -2 * htrace / 3

/-- For any marked absolute E IV base for the reduced structure Lie algebra of the Albert algebra,
the absolute fundamental weights restrict to the tabulated coefficients of `t₁` and `t₁+t₂`.
Absolute weights are those of the complexified Lie algebra, not the restricted ones. -/
theorem native_eiv_base_fundamental_restrictions
    {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (ι : SplitDiagonal 3 → H) (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6)
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (label i) (label j))
    (hR : ∀ j : b.support, ∀ a, (j.val : H → ℂ) (ι a) =
      if label j = 0 then (α a : ℂ) else if label j = 5 then (γ a : ℂ) else 0)
    (i : Fin 6) (a : SplitDiagonal 3) :
    EIV.ordinaryFundamentalWeight b label.symm i (ι a) =
      ((EIV.fundamental i).1 : ℂ) * (a.val 0 : ℂ) +
      ((EIV.fundamental i).2 : ℂ) * ((a.val 0 + a.val 1 : ℝ) : ℂ) := by
  let res := restrictToSplit ι
  have hc (i j : Fin 6) : b.cartanMatrix (label.symm i) (label.symm j) = CartanMatrix.E 6 i j := by
    simpa only [label.apply_symm_apply] using hC (label.symm i) (label.symm j)
  have hSimple (j : Fin 6) : res (EIV.ordinarySimpleFunctional b label.symm j) =
      fun a => if j = 0 then (α a : ℂ) else if j = 5 then (γ a : ℂ) else 0 := by
    funext a
    change ((label.symm j).val : H → ℂ) (ι a) = _
    simpa only [label.apply_symm_apply] using hR (label.symm j) a
  have hLeft : res (EIV.ordinarySimpleFunctional b label.symm 0) = fun a => (α a : ℂ) := by
    simpa using hSimple 0
  have hRight : res (EIV.ordinarySimpleFunctional b label.symm 5) = fun a => (γ a : ℂ) := by
    simpa using hSimple 5
  have hBlack (j : Fin 4) : res (EIV.ordinarySimpleFunctional b label.symm ⟨j.val+1, by omega⟩) = 0 := by
    have hn₀ : (⟨j.val+1, by omega⟩ : Fin 6) ≠ 0 := by
      intro h
      have he := congrArg Fin.val h
      change j.val + 1 = 0 at he
      omega
    have hn₅ : (⟨j.val+1, by omega⟩ : Fin 6) ≠ 5 := by
      intro h
      have he := congrArg Fin.val h
      change j.val + 1 = 5 at he
      omega
    change res (EIV.ordinarySimpleFunctional b label.symm ⟨j.val+1, by omega⟩) = fun _ => 0
    simpa only [ite_eq_right hn₀, ite_eq_right hn₅] using hSimple ⟨j.val+1, by omega⟩
  have h := congrFun (EIV.restrict_ordinaryFundamentalWeight b label.symm hc res _ _ hLeft hRight hBlack i) a
  simpa only [res, restrictToSplit, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, (restrictedFundamentals_apply a).1, (restrictedFundamentals_apply a).2] using h

set_option maxHeartbeats 600000 in
/-- On a marked base with these six restrictions, no dominant-integral absolute
functional restricts to the half-weight `t₁`. -/
theorem no_native_eiv_dominant_half_restriction
    {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra]
    (ι : SplitDiagonal 3 → H) (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6)
    (hWeights : ∀ (i : Fin 6) (a : SplitDiagonal 3),
      EIV.ordinaryFundamentalWeight b label.symm i (ι a) =
        ((EIV.fundamental i).1 : ℂ) * (a.val 0 : ℂ) +
        ((EIV.fundamental i).2 : ℂ) * ((a.val 0 + a.val 1 : ℝ) : ℂ))
    (μ : Dual ℂ H) (c : Fin 6 → ℕ)
    (hDominant : ∀ i, μ ((IsKilling.rootSystem H).coroot (label.symm i : b.support)) = (c i : ℂ)) :
    ¬ ∀ a : SplitDiagonal 3, μ (ι a) = (a.val 0 : ℂ) := by
  classical
  have hExpand : μ = ∑ i, (c i : ℂ) • EIV.ordinaryFundamentalWeight b label.symm i := by
    apply b.toCoweightBasis.ext
    intro j
    let k := label j
    have hk : label.symm k = j := label.symm_apply_apply j
    have hδ (i : Fin 6) : EIV.ordinaryFundamentalWeight b label.symm i (b.toCoweightBasis j) =
        if i = k then 1 else 0 := by
      have h := EIV.ordinaryFundamentalWeight_apply_coroot b label.symm i k
      rw [hk] at h
      simpa only [b.toCoweightBasis_apply] using h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h := hDominant k
    rw [hk] at h
    simpa [b.toCoweightBasis_apply] using h
  let probe : SplitDiagonal 3 :=
    ⟨![1,0,-1], by change (∑ i : Fin 3, (![1,0,-1] : Fin 3 → ℝ) i) = 0; norm_num [Fin.sum_univ_three]⟩
  have hprobe (i : Fin 6) : EIV.ordinaryFundamentalWeight b label.symm i (ι probe) =
      ((EIV.fundamental i).1 : ℂ) + ((EIV.fundamental i).2 : ℂ) := by
    rw [hWeights i probe]
    norm_num [probe]
  intro hHalf
  have h := hHalf probe
  rw [hExpand] at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hprobe, mul_add, Finset.sum_add_distrib] at h
  have h0 : (probe.val 0 : ℂ) = 1 := by norm_num [probe]
  rw [h0] at h
  apply EIV.no_dominant_restriction_of_total_one c
  change ((∑ i, c i * (EIV.fundamental i).1) + ∑ i, c i * (EIV.fundamental i).2) = 1
  exact_mod_cast h

set_option maxHeartbeats 650000 in
/-- The reduced structure Lie algebra of the Albert algebra admits an absolute E IV base whose six
fundamental weights realize the restricted table in the frame. -/
theorem exists_native_eiv_fundamental_restrictions :
    ∃ (H : LieSubalgebra ℂ 𝔤C) (_c : H.IsCartanSubalgebra)
      (hs : complexifySubalgebra standardFrame.splitCartan ≤ H), finrank ℂ H = 6 ∧
      ∃ (b : (IsKilling.rootSystem H).Base) (label : b.support ≃ Fin 6),
        (∀ i j, b.cartanMatrix i j = CartanMatrix.E 6 (label i) (label j)) ∧
        ∀ (i : Fin 6) (a : SplitDiagonal 3),
          EIV.ordinaryFundamentalWeight b label.symm i (complexCartanSplitInclusion H hs a) =
            ((EIV.fundamental i).1 : ℂ) * (a.val 0 : ℂ) +
            ((EIV.fundamental i).2 : ℂ) * ((a.val 0 + a.val 1 : ℝ) : ℂ) := by
  apply exists_native_eiv_base.elim
  intro H hH
  apply hH.elim
  intro hC dataH
  let _ : H.IsCartanSubalgebra := hC
  obtain ⟨hs, hDim, b, label, hCartan, hRestriction⟩ := dataH
  exact ⟨H, hC, hs, hDim, b, label, hCartan,
    native_eiv_base_fundamental_restrictions (H := H) (complexCartanSplitInclusion H hs)
      b label hCartan hRestriction⟩

/-- The obstruction holds on any compatible absolute base of a
rank-six Cartan containing the split plane, the span of the `H_a`. -/
theorem no_native_eiv_dominant_half_restriction_of_compatible
    {H : LieSubalgebra ℂ 𝔤C} [H.IsCartanSubalgebra] (hH : finrank ℂ H = 6)
    (ι : SplitDiagonal 3 → H) (hι : ∀ a, (ι a : 𝔤C) = 1 ⊗ₜ[ℝ] standardFrame.diagonalLieMap a)
    (b : (IsKilling.rootSystem H).Base)
    (hCompatible : ∀ a : SplitDiagonal 3, Antitone a.val → ∀ j ∈ b.support,
      0 ≤ ((j : H → ℂ) (ι a)).re ∧ ((j : H → ℂ) (ι a)).im = 0)
    (μ : Dual ℂ H)
    (hDominant : ∀ j : b.support, ∃ k : ℕ, μ ((IsKilling.rootSystem H).coroot j.val) = (k : ℂ)) :
    ¬ ∀ a : SplitDiagonal 3, μ (ι a) = (a.val 0 : ℂ) := by
  obtain ⟨label, hCartan, hRestriction⟩ := eivBase_of_compatible (H := H) hH ι hι b hCompatible
  choose c hc using fun i : Fin 6 => hDominant (label.symm i)
  exact no_native_eiv_dominant_half_restriction ι b label
    (native_eiv_base_fundamental_restrictions ι b label hCartan hRestriction) μ c hc

end FiniteMemory.Jordan.Native
