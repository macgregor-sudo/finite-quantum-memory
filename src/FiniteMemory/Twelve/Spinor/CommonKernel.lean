module

public import FiniteMemory.Twelve.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
Fact (iv) of step 5 of the proof of Theorem 6.9, for every `HalfSpinModel`, as the upper bound
that the proof uses.

If `A = A' ⊕ ⟨a⟩` is totally isotropic of dimension at most `4`, choose `b ⊥ A'` with `(a, b) = 1`
and a non-isotropic `c ⊥ A + ⟨b⟩` (it exists, or `(A + ⟨b⟩)^⊥ + ⟨a⟩` would be a totally isotropic
space of dimension `≥ 6`). Let `c^♭` be the action
of `c` from `Δ'` to `Δ`. Then `J = c^♭ ∘ b` maps the common kernel `K(A)` injectively into
`K(A')` with `J(K(A)) ∩ K(A) = 0`, since `a · J x = −2 c · x`. Hence `2 dim K(A) ≤ dim K(A')`,
and `dim K(A) ≤ 2^(4 − dim A)`. This replaces the printed appeal to Witt's theorem and
Chevalley's exterior model.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Spinor

open FiniteMemory.Twelve Module

theorem qform_add (a b : SpinVec) : qform (a + b) = qform a + qform b + 2 * polar a b := by
  simp only [qform, polar, Pi.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring

theorem polar_comm (a b : SpinVec) : polar a b = polar b a := by
  simp only [polar]; rw [mul_comm (a 0)]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem polar_add_l (a b c : SpinVec) : polar (a + b) c = polar a c + polar b c := by
  simp only [polar, Pi.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring
theorem polar_add_r (a b c : SpinVec) : polar a (b + c) = polar a b + polar a c := by
  simp only [polar, Pi.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring
theorem polar_smul_l (r : ℂ) (a c : SpinVec) : polar (r • a) c = r * polar a c := by
  simp only [polar, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring
theorem polar_smul_r (r : ℂ) (a c : SpinVec) : polar a (r • c) = r * polar a c := by
  simp only [polar, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring

theorem polar_self (a : SpinVec) : polar a a = qform a := by
  simp only [polar, qform, sq]

/-- The polarization as a bilinear form. -/
def polarB : LinearMap.BilinForm ℂ SpinVec :=
  LinearMap.mk₂ ℂ polar
    (fun a b c => by simp only [polar, Pi.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring)
    (fun r a b => by simp only [polar, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      Fin.sum_univ_zero]; ring)
    (fun a b c => by simp only [polar, Pi.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; ring)
    (fun r a b => by simp only [polar, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      Fin.sum_univ_zero]; ring)

theorem polarB_apply (a b : SpinVec) : polarB a b = polar a b := rfl

theorem polarB_refl : polarB.IsRefl := fun a b h => by rw [polarB_apply, polar_comm]; exact h

theorem polarB_nondeg : polarB.Nondegenerate := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · funext i
    have h := hm (Pi.single i 1)
    rw [polarB_apply] at h
    fin_cases i <;> simpa [polar, Fin.sum_univ_succ, Pi.single_apply] using h
  · funext i
    have h := hm (Pi.single i 1)
    rw [polarB_apply] at h
    fin_cases i <;> simpa [polar, Fin.sum_univ_succ, Pi.single_apply] using h

theorem mem_polarB_orth {W : Submodule ℂ SpinVec} {m : SpinVec} :
    m ∈ LinearMap.BilinForm.orthogonal polarB W ↔ ∀ n ∈ W, polar n m = 0 := by
  simp [LinearMap.BilinForm.mem_orthogonal_iff, polarB_apply]

/-- A totally isotropic subspace of `ℂ¹⁰` has dimension at most `5`. -/
theorem finrank_le_five_of_isotropic (T : Submodule ℂ SpinVec)
    (hT : ∀ a ∈ T, ∀ b ∈ T, polar a b = 0) : finrank ℂ T ≤ 5 := by
  have hle : T ≤ LinearMap.BilinForm.orthogonal polarB T := fun m hm => mem_polarB_orth.2 fun n hn => hT n hn m hm
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal polarB_nondeg T
  have h3 : finrank ℂ SpinVec = 10 := by simp
  omega

variable (M : HalfSpinModel)

theorem cliff_polar (a b : SpinVec) (s : Spinor) :
    M.actDual a (M.act b s) + M.actDual b (M.act a s) = (2 * polar a b) • s := by
  have h := M.clifford (a + b) s
  simp only [map_add, LinearMap.add_apply, qform_add, add_smul] at h
  rw [M.clifford a, M.clifford b] at h
  rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

theorem cliff_polar' (a b : SpinVec) (s : Spinor) :
    M.act a (M.actDual b s) + M.act b (M.actDual a s) = (2 * polar a b) • s := by
  have h := M.clifford' (a + b) s
  simp only [map_add, LinearMap.add_apply, qform_add, add_smul] at h
  rw [M.clifford' a, M.clifford' b] at h
  rw [← sub_eq_zero] at h ⊢; rw [← h]; abel

/-- Common kernel in `Δ` of a subspace of `ℂ¹⁰`. -/
def commonKer (A : Submodule ℂ SpinVec) : Submodule ℂ Spinor :=
  ⨅ a : A, LinearMap.ker (M.act (a : SpinVec))

theorem mem_commonKer {A : Submodule ℂ SpinVec} {s : Spinor} :
    s ∈ commonKer M A ↔ ∀ a ∈ A, M.act a s = 0 := by
  simp [commonKer, Submodule.mem_iInf]

theorem commonKer_anti {A B : Submodule ℂ SpinVec} (h : A ≤ B) : commonKer M B ≤ commonKer M A :=
  fun _ hs => (mem_commonKer M).2 fun a ha => (mem_commonKer M).1 hs a (h ha)

/-- The halving step. -/
theorem halving (A' : Submodule ℂ SpinVec) (a : SpinVec) (ha : a ∉ A')
    (hiso : ∀ x ∈ A' ⊔ ℂ ∙ a, ∀ y ∈ A' ⊔ ℂ ∙ a, polar x y = 0)
    (hdim : finrank ℂ (A' ⊔ ℂ ∙ a : Submodule ℂ SpinVec) ≤ 4) :
    2 * finrank ℂ (commonKer M (A' ⊔ ℂ ∙ a)) ≤ finrank ℂ (commonKer M A') := by
  set A := A' ⊔ ℂ ∙ a with hA
  have haA : a ∈ A := Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
  have hA'A : A' ≤ A := le_sup_left
  have ha0 : a ≠ 0 := fun h => ha (h ▸ A'.zero_mem)
  -- choose `b`
  obtain ⟨b, hbA', hab⟩ : ∃ b, (∀ x ∈ A', polar x b = 0) ∧ polar a b = 1 := by
    by_contra hcon
    push Not at hcon
    have : a ∈ LinearMap.BilinForm.orthogonal polarB (LinearMap.BilinForm.orthogonal polarB A') := by
      refine mem_polarB_orth.2 fun n hn => ?_
      have hn' := mem_polarB_orth.1 hn
      by_contra hne
      rw [polar_comm] at hne
      apply hcon ((polar a n)⁻¹ • n) (fun x hx => by
        rw [show polar x ((polar a n)⁻¹ • n) = polarB x ((polar a n)⁻¹ • n) from rfl, map_smul,
          polarB_apply, hn' x hx, smul_zero])
      rw [show polar a ((polar a n)⁻¹ • n) = polarB a ((polar a n)⁻¹ • n) from rfl, map_smul,
        polarB_apply, smul_eq_mul, inv_mul_cancel₀ hne]
    rw [LinearMap.BilinForm.orthogonal_orthogonal polarB_nondeg polarB_refl] at this
    exact ha this
  -- choose `c`
  set C := LinearMap.BilinForm.orthogonal polarB (A ⊔ ℂ ∙ b) with hC
  have hCdim : 5 ≤ finrank ℂ C := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal polarB_nondeg (A ⊔ ℂ ∙ b)
    have h2 : finrank ℂ (A ⊔ ℂ ∙ b : Submodule ℂ SpinVec) ≤ finrank ℂ A + 1 := by
      have := Submodule.finrank_add_le_finrank_add_finrank A (ℂ ∙ b)
      have h3 : finrank ℂ (ℂ ∙ b) ≤ 1 := (finrank_span_le_card ({b} : Set SpinVec)).trans (by simp)
      omega
    have h3 : finrank ℂ SpinVec = 10 := by simp
    rw [← hC] at h1
    omega
  have hCperp : ∀ c ∈ C, ∀ x ∈ A ⊔ ℂ ∙ b, polar x c = 0 := fun c hc => mem_polarB_orth.1 hc
  obtain ⟨c, hcC, hqc⟩ : ∃ c ∈ C, qform c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hpolC : ∀ x ∈ C, ∀ y ∈ C, polar x y = 0 := by
      intro x hx y hy
      have := qform_add x y
      rw [hcon x hx, hcon y hy, hcon (x + y) (C.add_mem hx hy)] at this
      linear_combination -this / 2
    have haC : a ∉ C := by
      intro h
      have := hCperp a h b (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))
      rw [polar_comm, hab] at this
      exact one_ne_zero this
    have hiso2 : ∀ x ∈ C ⊔ ℂ ∙ a, ∀ y ∈ C ⊔ ℂ ∙ a, polar x y = 0 := by
      intro x hx y hy
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy2
      have e1 := hpolC x1 hx1 y1 hy1
      have e2 := hCperp x1 hx1 a (Submodule.mem_sup_left haA)
      have e3 := hCperp y1 hy1 a (Submodule.mem_sup_left haA)
      have e4 := hiso a haA a haA
      rw [polar_add_l, polar_add_r, polar_add_r, polar_smul_l, polar_smul_l, polar_smul_r,
        polar_smul_r, polar_comm x1 a, e1, e2, e3, e4]
      ring
    have hdisj : C ⊓ ℂ ∙ a = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxC, hxa⟩ := Submodule.mem_inf.1 hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hxa
      by_cases hr : r = 0
      · simp [hr]
      · exact absurd ((C.smul_mem_iff hr).1 hxC) haC
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (ℂ ∙ a)
    rw [hdisj, finrank_bot, finrank_span_singleton ha0] at h1
    have := finrank_le_five_of_isotropic _ hiso2
    omega
  -- the map `J`
  set J : Spinor →ₗ[ℂ] Spinor := (M.actDual c).comp (M.act b) with hJ
  have hbA'' : ∀ x ∈ A', polar x c = 0 := fun x hx =>
    hCperp c hcC x (Submodule.mem_sup_left (hA'A hx))
  have hac : polar a c = 0 := hCperp c hcC a (Submodule.mem_sup_left haA)
  have hJK : ∀ x ∈ commonKer M A, J x ∈ commonKer M A' := by
    intro x hx
    refine (mem_commonKer M).2 fun a' ha' => ?_
    have h1 := cliff_polar' M a' c (M.act b x)
    have h2 := cliff_polar M a' b x
    rw [(mem_commonKer M).1 hx a' (hA'A ha'), map_zero, add_zero, hbA' a' ha', mul_zero,
      zero_smul] at h2
    rw [h2, map_zero, add_zero, hbA'' a' ha', mul_zero, zero_smul] at h1
    simpa [hJ] using h1
  have hJa : ∀ x ∈ commonKer M A, M.act a (J x) = -(2 : ℂ) • M.act c x := by
    intro x hx
    have h1 := cliff_polar' M a c (M.act b x)
    have h2 := cliff_polar M a b x
    rw [(mem_commonKer M).1 hx a haA, map_zero, add_zero, hab, mul_one] at h2
    rw [h2, hac, mul_zero, zero_smul, map_smul] at h1
    simp only [hJ, LinearMap.comp_apply]
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact h1
  have hJinj : ∀ x ∈ commonKer M A, J x ∈ commonKer M A → x = 0 := by
    intro x hx hJx
    have h1 := hJa x hx
    rw [(mem_commonKer M).1 hJx a haA] at h1
    have h2 : M.act c x = 0 := by
      have := congrArg (fun y => (-(2 : ℂ))⁻¹ • y) h1
      simpa using this.symm
    have h3 := M.clifford c x
    rw [h2, map_zero] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hqc
  -- dimension count
  set K := commonKer M A
  have hinjR : Function.Injective (J.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
    have := hJinj x x.2 (hx ▸ K.zero_mem)
    simp [Subtype.ext_iff, this]
  have hfr : finrank ℂ (K.map J) = finrank ℂ K := by
    rw [← LinearMap.range_domRestrict]; exact LinearMap.finrank_range_of_inj hinjR
  have hdisj : K ⊓ K.map J = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hyK, hyJ⟩ := Submodule.mem_inf.1 hy
    obtain ⟨x, hxK, rfl⟩ := Submodule.mem_map.1 hyJ
    have := hJinj x hxK hyK
    simp [this]
  have hsup : K ⊔ K.map J ≤ commonKer M A' := by
    refine sup_le (commonKer_anti M hA'A) ?_
    rintro y ⟨x, hxK, rfl⟩
    exact hJK x hxK
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (K.map J)
  rw [hdisj, finrank_bot, hfr] at h1
  have h2 := Submodule.finrank_mono hsup
  omega

theorem commonKer_bound : ∀ m : ℕ, ∀ A : Submodule ℂ SpinVec, (∀ a ∈ A, ∀ b ∈ A, polar a b = 0) →
    finrank ℂ A = m → m ≤ 4 → finrank ℂ (commonKer M A) * 2 ^ m ≤ 16 := by
  intro m
  induction m with
  | zero =>
    intro A _ _ _
    have := Submodule.finrank_le (commonKer M A)
    simpa using this
  | succ m ih =>
    intro A hA hm hm4
    have hne : A ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hm; omega
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl (ℂ ∙ a)
    set A' := A ⊓ q
    have hsup : A' ⊔ ℂ ∙ a = A := by
      have hle : ℂ ∙ a ≤ A := (Submodule.span_singleton_le_iff_mem a A).2 haA
      calc A' ⊔ ℂ ∙ a = ℂ ∙ a ⊔ q ⊓ A := by rw [sup_comm, inf_comm]
        _ = (ℂ ∙ a ⊔ q) ⊓ A := (sup_inf_assoc_of_le q hle).symm
        _ = A := by rw [hq.sup_eq_top, top_inf_eq]
    have haA' : a ∉ A' := by
      intro h
      have : a ∈ (ℂ ∙ a) ⊓ q := Submodule.mem_inf.2 ⟨Submodule.mem_span_singleton_self a,
        (Submodule.mem_inf.1 h).2⟩
      rw [hq.inf_eq_bot] at this
      exact ha0 ((Submodule.mem_bot ℂ).1 this)
    have hdisj : A' ⊓ ℂ ∙ a = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxA', hxa⟩ := Submodule.mem_inf.1 hx
      have : x ∈ (ℂ ∙ a) ⊓ q := Submodule.mem_inf.2 ⟨hxa, (Submodule.mem_inf.1 hxA').2⟩
      rwa [hq.inf_eq_bot] at this
    have hdimA' : finrank ℂ A' = m := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq A' (ℂ ∙ a)
      rw [hdisj, finrank_bot, finrank_span_singleton ha0, hsup, hm] at h1
      omega
    have hA'iso : ∀ x ∈ A', ∀ y ∈ A', polar x y = 0 := fun x hx y hy =>
      hA x (Submodule.mem_inf.1 hx).1 y (Submodule.mem_inf.1 hy).1
    have ih' := ih A' hA'iso hdimA' (by omega)
    have hh := halving M A' a haA' (by rw [hsup]; exact hA) (by rw [hsup, hm]; exact hm4)
    rw [hsup] at hh
    rw [pow_succ]
    calc finrank ℂ (commonKer M A) * (2 ^ m * 2) = (2 * finrank ℂ (commonKer M A)) * 2 ^ m := by ring
      _ ≤ finrank ℂ (commonKer M A') * 2 ^ m := Nat.mul_le_mul_right _ hh
      _ ≤ 16 := ih'

theorem factIV_all : M.FactIV := by
  intro A hA hA4
  have h := commonKer_bound M (finrank ℂ A) A hA rfl hA4
  have h' : finrank ℂ (commonKer M A) * 2 ^ finrank ℂ A ≤ 2 ^ (4 - finrank ℂ A) * 2 ^ finrank ℂ A := by
    rw [← pow_add, Nat.sub_add_cancel hA4]; exact h
  exact Nat.le_of_mul_le_mul_right h' (by positivity)

end FiniteMemory.Twelve.Spinor
