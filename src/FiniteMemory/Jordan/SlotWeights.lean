module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-! Bounded weights for an `sl₂` triple. Generalized eigenspaces are used in
the shift argument, so no diagonalizability hypothesis is needed. -/

@[expose] public section
noncomputable section

open Module

namespace FiniteMemory.Jordan

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem shifted_product (H T : End ℂ V) (a μ : ℂ)
    (h : H * T = T * H + a • T) :
    (H - (μ + a) • 1) * T = T * (H - μ • 1) := by
  rw [sub_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_smul]
  abel

private theorem shifted_power (H T : End ℂ V) (a μ : ℂ) (k : ℕ)
    (h : H * T = T * H + a • T) :
    (H - (μ + a) • 1) ^ k * T = T * (H - μ • 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, shifted_product H T a μ h, ← mul_assoc, ih, mul_assoc, pow_succ]

theorem mapsTo_maxGenEigenspace_shift (H T : End ℂ V) (a μ : ℂ)
    (h : H * T = T * H + a • T) :
    Set.MapsTo T (H.maxGenEigenspace μ : Set V) (H.maxGenEigenspace (μ + a) : Set V) := by
  intro x hx
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace H μ x).mp hx
  apply (End.mem_maxGenEigenspace H (μ + a) (T x)).mpr
  refine ⟨k, ?_⟩
  rw [← mul_apply_eq_comp, shifted_power H T a μ k h, mul_apply_eq_comp, hk, map_zero]

private theorem eigenvalue_of_ne_zero_maxGenEigenspace {H : End ℂ V} {μ : ℂ} {x : V}
    (hx : x ∈ H.maxGenEigenspace μ) (hx0 : x ≠ 0) : H.HasEigenvalue μ := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace H μ x).mp hx
  apply End.hasEigenvalue_of_hasGenEigenvalue (k := k)
  exact (Submodule.ne_bot_iff _).mpr ⟨x, End.mem_genEigenspace_nat.mpr hk, hx0⟩

/-- If two successive shifts cannot both remain in the spectrum, the square
of the shifting operator vanishes on the full complex space. -/
theorem square_eq_zero_of_eigenvalue_shift [FiniteDimensional ℂ V]
    (H T : End ℂ V) (a : ℂ)
    (h : H * T = T * H + a • T)
    (hsep : ∀ μ, H.HasEigenvalue μ → ¬ H.HasEigenvalue (μ + a + a)) :
    T ^ 2 = 0 := by
  have htop : (⊤ : Submodule ℂ V) ≤ (T ^ 2).ker := by
    rw [← End.iSup_maxGenEigenspace_eq_top H]
    apply iSup_le
    intro μ x hx
    apply LinearMap.mem_ker.mpr
    by_contra hne
    have hx0 : x ≠ 0 := fun hz => hne (by rw [hz, map_zero])
    have hshift := mapsTo_maxGenEigenspace_shift H T a μ h hx
    have hshift' := mapsTo_maxGenEigenspace_shift H T a (μ + a) h hshift
    have hs : (T ^ 2) x ∈ H.maxGenEigenspace (μ + a + a) := by
      rw [pow_two, mul_apply_eq_comp]
      change T (T x) ∈ (H.maxGenEigenspace (μ + a + a) : Set V)
      exact hshift'
    exact hsep μ (eigenvalue_of_ne_zero_maxGenEigenspace hx hx0)
      (eigenvalue_of_ne_zero_maxGenEigenspace hs hne)
  ext x
  exact LinearMap.mem_ker.mp (htop Submodule.mem_top)

/-- The real-part interval `[-1,1]` forces both raising and lowering
operators of a normalized `sl₂` triple to square to zero. -/
theorem slotOperators_square_zero [FiniteDimensional ℂ V] (H e f : End ℂ V)
    (he : H * e = e * H + (2 : ℂ) • e)
    (hf : H * f = f * H + (-2 : ℂ) • f)
    (hb : ∀ μ, H.HasEigenvalue μ → -1 ≤ μ.re ∧ μ.re ≤ 1) :
    e ^ 2 = 0 ∧ f ^ 2 = 0 := by
  constructor
  · apply square_eq_zero_of_eigenvalue_shift H e 2 he
    intro μ hμ hν
    have hl := (hb μ hμ).1
    have hu := (hb _ hν).2
    norm_num [Complex.add_re] at hu
    linarith
  · apply square_eq_zero_of_eigenvalue_shift H f (-2) hf
    intro μ hμ hν
    have hu := (hb μ hμ).2
    have hl := (hb _ hν).1
    norm_num [Complex.add_re] at hl
    linarith

/-- A half-weight bound on a normalized `sl₂` triple gives the separable
annihilating polynomial `X³-X` for the diagonal operator. -/
theorem slotDiagonal_cube_eq_self [FiniteDimensional ℂ V] (H e f : End ℂ V)
    (he : H * e = e * H + (2 : ℂ) • e)
    (hf : H * f = f * H + (-2 : ℂ) • f)
    (hH : H = e * f - f * e)
    (hb : ∀ μ, H.HasEigenvalue μ → -1 ≤ μ.re ∧ μ.re ≤ 1) :
    H ^ 3 = H := by
  obtain ⟨he2, hf2⟩ := slotOperators_square_zero H e f he hf hb
  rw [pow_two] at he2 hf2
  have he' : H * e - e * H = (2 : ℂ) • e := by rw [he]; abel
  have hf' : H * f - f * H = (-2 : ℂ) • f := by rw [hf]; abel
  have hefe : e * f * e = e := by
    apply smul_right_injective (End ℂ V) (show (2 : ℂ) ≠ 0 by norm_num)
    change (2 : ℂ) • (e * f * e) = (2 : ℂ) • e
    rw [← he', hH, sub_mul, mul_sub,
      show (f * e) * e = 0 by rw [mul_assoc, he2, mul_zero],
      show e * (e * f) = 0 by rw [← mul_assoc, he2, zero_mul]]
    rw [sub_zero, zero_sub, sub_neg_eq_add, ← mul_assoc, two_smul]
  have hfef : f * e * f = f := by
    apply smul_right_injective (End ℂ V) (show (-2 : ℂ) ≠ 0 by norm_num)
    change (-2 : ℂ) • (f * e * f) = (-2 : ℂ) • f
    rw [← hf', hH, sub_mul, mul_sub,
      show (e * f) * f = 0 by rw [mul_assoc, hf2, mul_zero],
      show f * (f * e) = 0 by rw [← mul_assoc, hf2, zero_mul]]
    rw [sub_zero, zero_sub, ← mul_assoc]
    module
  have hpos : (e * f) * (e * f) = e * f := by
    rw [← mul_assoc, hefe]
  have hneg : (f * e) * (f * e) = f * e := by
    rw [← mul_assoc, hfef]
  have horth₁ : (e * f) * (f * e) = 0 := by
    rw [mul_assoc, ← mul_assoc f, hf2, zero_mul, mul_zero]
  have horth₂ : (f * e) * (e * f) = 0 := by
    rw [mul_assoc, ← mul_assoc e, he2, zero_mul, mul_zero]
  have hsq : H ^ 2 = e * f + f * e := by
    rw [hH, pow_two, sub_mul, mul_sub, mul_sub, hpos, hneg, horth₁, horth₂]
    abel
  rw [pow_succ, hsq, hH, add_mul, mul_sub, mul_sub, hpos, hneg, horth₁, horth₂]
  abel

/-- The eigenvalues of an operator `H` with `H³ = H` are among the three real roots of the cubic. -/
theorem slotDiagonal_eigenvalue_cases {H : End ℂ V} (hH : H ^ 3 = H) {μ : ℂ}
    (hμ : H.HasEigenvalue μ) : μ = -1 ∨ μ = 0 ∨ μ = 1 := by
  obtain ⟨x, hx, hx0⟩ := (H.eigenspace μ).ne_bot_iff.mp hμ
  have he := End.mem_eigenspace_iff.mp hx
  have hp (n : ℕ) : (H ^ n) x = (μ ^ n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, he, map_smul, ih, smul_smul, mul_comm, pow_succ]
  have h := LinearMap.congr_fun hH x
  rw [hp, he] at h
  have hf : (μ ^ 3 - μ) • x = 0 := by rw [sub_smul, h, sub_self]
  have hn := (smul_eq_zero.mp hf).resolve_right hx0
  have hc : (μ + 1) * (μ * (μ - 1)) = 0 := by
    convert hn using 1
    ring
  rcases mul_eq_zero.mp hc with ha | hb
  · left
    linear_combination ha
  · rcases mul_eq_zero.mp hb with h0 | h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (sub_eq_zero.mp h1))

/-- The three eigenspaces of the diagonal operator `H` already span the module. -/
theorem slotDiagonal_eigenspaces_span {H : End ℂ V} (hH : H ^ 3 = H) :
    H.eigenspace (-1) ⊔ H.eigenspace 0 ⊔ H.eigenspace 1 = ⊤ := by
  let p : End ℂ V := (1 / 2 : ℂ) • (H ^ 2 + H)
  let q : End ℂ V := (1 / 2 : ℂ) • (H ^ 2 - H)
  let r : End ℂ V := 1 - H ^ 2
  have hmul : H * H ^ 2 = H := by rw [← pow_succ', hH]
  have hp : H * p = p := by
    dsimp only [p]
    rw [mul_smul_comm, mul_add, hmul, ← pow_two, add_comm]
  have hq : H * q = -q := by
    dsimp only [q]
    rw [mul_smul_comm, mul_sub, hmul, ← pow_two]
    module
  have hr : H * r = 0 := by
    dsimp only [r]
    rw [mul_sub, mul_one, hmul, sub_self]
  have hsum : (q + r) + p = 1 := by
    dsimp [q, r, p]
    module
  apply top_unique
  intro x _
  have hpx : p x ∈ H.eigenspace 1 := by
    apply End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp, hp, one_smul]
  have hqx : q x ∈ H.eigenspace (-1) := by
    apply End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp, hq, LinearMap.neg_apply, neg_one_smul]
  have hrx : r x ∈ H.eigenspace 0 := by
    apply End.mem_eigenspace_iff.mpr
    rw [← mul_apply_eq_comp, hr, zero_smul, LinearMap.zero_apply]
  have hx : (q x + r x) + p x ∈ H.eigenspace (-1) ⊔ H.eigenspace 0 ⊔ H.eigenspace 1 :=
    Submodule.mem_sup.mpr ⟨q x + r x, Submodule.mem_sup.mpr ⟨q x, hqx, r x, hrx, rfl⟩, p x, hpx, rfl⟩
  have hxx : (q x + r x) + p x = x := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using LinearMap.congr_fun hsum x
  exact hxx ▸ hx

/-- A shift by two has its whole image in the range of the corresponding
diagonal operator `H`. This avoids splitting off the zero-weight submodule. -/
theorem slotShift_range_le {H T : End ℂ V} (hH : H ^ 3 = H) {a : ℂ}
    (ha : a = 2 ∨ a = -2) (hT : H * T = T * H + a • T) :
    T.range ≤ H.range := by
  have hstep {μ : ℂ} (hm : μ + a ≠ 0) : H.eigenspace μ ≤ H.range.comap T := by
    intro x hx
    have h := LinearMap.congr_fun hT x
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
      End.mem_eigenspace_iff.mp hx, map_smul, ← add_smul] at h
    change T x ∈ H.range
    refine ⟨(μ + a)⁻¹ • T x, ?_⟩
    rw [map_smul, h, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have htop : (⊤ : Submodule ℂ V) ≤ H.range.comap T := by
    rw [← slotDiagonal_eigenspaces_span hH]
    rcases ha with rfl | rfl <;> exact sup_le (sup_le (hstep (by norm_num))
      (hstep (by norm_num))) (hstep (by norm_num))
  exact LinearMap.range_le_iff_comap.mpr (top_unique htop)

theorem slotDiagonal_isSemisimple {H : End ℂ V} (hH : H ^ 3 = H) : H.IsSemisimple := by
  let roots (i : Fin 3) : ℂ := (i.val : ℂ) - 1
  have hinj : Function.Injective roots := by
    intro i j hij
    apply Fin.ext
    have h := congrArg (fun z : ℂ => z + 1) hij
    simp only [roots, sub_add_cancel] at h
    exact_mod_cast h
  let p := ∏ i, (Polynomial.X - Polynomial.C (roots i))
  have hsep : p.Separable := Polynomial.separable_prod_X_sub_C_iff.mpr hinj
  apply End.isSemisimple_of_squarefree_aeval_eq_zero (p := p) hsep.squarefree
  have h0 : roots 0 = -1 := by norm_num [roots]
  have h1 : roots 1 = 0 := by norm_num [roots]
  have h2 : roots 2 = 1 := by norm_num [roots]
  have hp : p = Polynomial.X ^ 3 - Polynomial.X := by
    dsimp only [p]
    rw [Fin.prod_univ_three, h0, h1, h2, map_neg, map_zero, map_one]
    ring
  rw [hp, map_sub, map_pow, Polynomial.aeval_X, hH, sub_self]

theorem simultaneous_slotDiagonals_span {ι : Type*} [FiniteDimensional ℂ V]
    (H : ι → End ℂ V) (hcomm : Pairwise fun i j => Commute (H i) (H j))
    (hcubic : ∀ i, H i ^ 3 = H i) :
    ⨆ χ : ι → ℂ, ⨅ i, (H i).eigenspace (χ i) = ⊤ := by
  have h := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    H hcomm (fun i => End.iSup_maxGenEigenspace_eq_top (H i))
  simpa only [(slotDiagonal_isSemisimple (hcubic _)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
    using h

end FiniteMemory.Jordan
