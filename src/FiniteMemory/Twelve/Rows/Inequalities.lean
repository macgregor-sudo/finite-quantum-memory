module

public import FiniteMemory.Twelve.Rows.Cases
public import FiniteMemory.Twelve.Rows.RealPoint
public import FiniteMemory.Twelve.Rows.HessianColumns

/-!
Inequalities (I1)–(I3) for step 6 of the proof of Theorem 6.9, and their real analogues for
Proposition 7.1, in a pointwise linear form. The labels (I1)–(I4) and the letter `μ` are names used
in this package, not in the paper.

Objects, for `H : HessianData` and a half-spin model `M`:
* `R = Rsp H ⊆ (ℂ¹⁶)^j`, the span of the row forms `ξ_y` (`ξ_y` has `s`-th column
  `k ↦ ∑_a y_a D(e_k)_{a s}`), `ϱ = dim R ≤ m`;
* `K_n ξ = (n · ξ_s)_s` and `R_n = ker (K_n|_R)`;
* `α` = least `dim R_n` over nonzero null `n` (maximal rank of `K_n|_R` on the null quadric);
* `Inc n ξ`: `n` nonzero null with `dim R_n = α`, `0 ≠ ξ ∈ R_n`;
* `μ` = greatest column rank of `ξ` over `Inc`, `ν` = least `dim Ann ξ` over `Inc`.

In the paper `α` is the constant `dim R_n` on a nonempty Zariski-open set of null directions, and
`ν` is the least `dim Ann ξ` on `Y`, the closure in `ℙ(R)` of the image of the pairs `([n], [ξ])`
over that set. These are the same numbers as the extremal values here. The paper gets (I1) by
counting the pairs by direction and by row. It uses (I2) and (I3) without naming them: at a real
point the `α` rows of a basis of `R_n` together supply four independent values by (♠), and fact
(iv) bounds the rank of each row.

Proved here: (I1) `9 + α ≤ ϱ + ν` (tangent form), (I2) `4 ≤ α μ` (`8` for real data) from (♠) at a
real point of maximal rank, (I3) `μ ≤ 2^(4-ν)` from fact (iv), and `1 ≤ ν ≤ 5`, `μ ≤ j`, `ϱ ≤ m`.
`rowsBound_of_spinorFacts` takes (I4) for step 7 as the hypothesis `CodimTwo`, proved in
`FiniteMemory.Twelve.CodimensionTwo`.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve.Rows

open FiniteMemory.Twelve FiniteMemory.Twelve.Spinor FiniteMemory.Twelve.RowsAlg
  FiniteMemory.Twelve.RowsCone FiniteMemory.Twelve.RealDensity FiniteMemory.Twelve.RowsOct
  FiniteMemory.Twelve.RowsSpade AlbertSequential Module
open scoped Matrix

section defs

variable (H : HessianData) (M : HalfSpinModel)

/-- `j`-tuples of columns in `Δ = ℂ¹⁶`. -/
abbrev Cols := Fin H.j → Spinor

/-- `y ↦ ξ_y`. -/
def xiLin : (Fin H.m → ℂ) →ₗ[ℂ] Cols H where
  toFun y := fun s k => ∑ a, y a * H.D (ebas k) a s
  map_add' y y' := by funext s k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c y := by funext s k; simp [Finset.mul_sum, mul_assoc]

/-- The span `R` of the row forms. -/
def Rsp : Submodule ℂ (Cols H) := LinearMap.range (xiLin H)

/-- `ϱ = dim R`. -/
def rho : ℕ := finrank ℂ (Rsp H)

/-- `K_n ξ = (n · ξ_s)_s`. -/
def Kfull : SpinVec →ₗ[ℂ] Cols H →ₗ[ℂ] Cols H :=
  LinearMap.mk₂ ℂ (fun n ξ => fun s => M.act n (ξ s))
    (fun n n' ξ => by funext s; simp)
    (fun c n ξ => by funext s; simp)
    (fun n ξ ξ' => by funext s; simp)
    (fun c n ξ => by funext s; simp)

theorem Kfull_apply (n : SpinVec) (ξ : Cols H) (s : Fin H.j) :
    Kfull H M n ξ s = M.act n (ξ s) := rfl

/-- `K_n` restricted to `R`. -/
def Kfam : SpinVec →ₗ[ℂ] Rsp H →ₗ[ℂ] Cols H := (Kfull H M).compl₂ (Rsp H).subtype

theorem Kfam_apply (n : SpinVec) (ξ : Rsp H) : Kfam H M n ξ = Kfull H M n ξ := rfl

def NullNZ (n : SpinVec) : Prop := n ≠ 0 ∧ qform n = 0

/-- `dim R_n`. -/
def kerdim (n : SpinVec) : ℕ := finrank ℂ (LinearMap.ker (Kfam H M n))

/-- `α`: the least `dim R_n` over nonzero null `n`. -/
def alpha : ℕ := sInf {d | ∃ n, NullNZ n ∧ kerdim H M n = d}

/-- The incidence: `n` of maximal rank, `0 ≠ ξ ∈ R_n`. -/
def Inc (n : SpinVec) (ξ : Rsp H) : Prop :=
  NullNZ n ∧ kerdim H M n = alpha H M ∧ Kfam H M n ξ = 0 ∧ ξ ≠ 0

/-- Column rank. -/
def colRank (ξ : Cols H) : ℕ := finrank ℂ (Submodule.span ℂ (Set.range ξ))

/-- `Ann ξ = {n : n · ξ_s = 0 ∀ s}`. -/
def annS (ξ : Cols H) : Submodule ℂ SpinVec := LinearMap.ker ((Kfull H M).flip ξ)

def muSet : Set ℕ := {r | ∃ n ξ, Inc H M n ξ ∧ colRank H (ξ : Cols H) = r}

/-- `μ`: the greatest column rank on the incidence. -/
def mu : ℕ := sSup (muSet H M)

def nuSet : Set ℕ := {d | ∃ n ξ, Inc H M n ξ ∧ finrank ℂ (annS H M (ξ : Cols H)) = d}

/-- `ν`: the least annihilator dimension on the incidence. -/
def nu : ℕ := sInf (nuSet H M)

end defs

/-- (I4), for step 7, as an explicit hypothesis: `11 + α ≤ ϱ + ν` when `α, ν ≥ 2`. The paper proves
`dim Y ≤ ϱ − 3` in this case, for the closure `Y` in `ℙ(R)` of the image of the incidence; together
with its count `8 + α − ν ≤ dim Y` this is the same inequality. -/
def CodimTwo : Prop :=
  ∀ (H : HessianData) (M : HalfSpinModel), M.MatchesGamma → M.FactI → M.FactII → M.FactIII →
    M.FactIV → 2 ≤ H.j → 2 ≤ alpha H M → 2 ≤ nu H M → 11 + alpha H M ≤ rho H + nu H M

section lemmas

variable (H : HessianData) (M : HalfSpinModel)

theorem rho_le : rho H ≤ H.m := by
  have := LinearMap.finrank_range_le (xiLin H)
  rw [Module.finrank_fin_fun] at this
  exact this

theorem colRank_le (ξ : Cols H) : colRank H ξ ≤ H.j := by
  exact (finrank_range_le_card (R := ℂ) ξ).trans_eq (Fintype.card_fin _)

theorem nullNZ_of_realUnit {v : Fin 10 → ℝ} (hv : IsRealUnit v) :
    NullNZ (fun k => (v k : ℂ)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 0
    simp [hv.1] at this
  · have h2 := hv.2
    rw [Fin.sum_univ_succ, hv.1] at h2
    have h1 : ∑ i : Fin 9, v i.succ ^ 2 = 1 := by linarith
    simp only [qform, hv.1]
    have : (∑ i : Fin 9, ((v i.succ : ℂ)) ^ 2) = ((∑ i : Fin 9, v i.succ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, h1]; simp

theorem exists_realUnit : ∃ v : Fin 10 → ℝ, IsRealUnit v :=
  ⟨fun k => if k.val < 2 then 1 else 0, by
    refine ⟨by simp, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num⟩

theorem exists_nullNZ : ∃ n, NullNZ n := by
  obtain ⟨v, hv⟩ := exists_realUnit
  exact ⟨_, nullNZ_of_realUnit hv⟩

theorem alpha_spec : ∃ n, NullNZ n ∧ kerdim H M n = alpha H M := by
  obtain ⟨n, hn⟩ := exists_nullNZ
  have hne : {d | ∃ n, NullNZ n ∧ kerdim H M n = d}.Nonempty := ⟨_, n, hn, rfl⟩
  exact Nat.sInf_mem hne

theorem alpha_le {n : SpinVec} (hn : NullNZ n) : alpha H M ≤ kerdim H M n :=
  Nat.sInf_le ⟨n, hn, rfl⟩

theorem rank_add_kerdim (n : SpinVec) :
    finrank ℂ (LinearMap.range (Kfam H M n)) + kerdim H M n = rho H :=
  LinearMap.finrank_range_add_finrank_ker _

theorem hmax {n : SpinVec} (hk : kerdim H M n = alpha H M) :
    ∀ n', qform n' = 0 → finrank ℂ (LinearMap.range (Kfam H M n')) ≤
      finrank ℂ (LinearMap.range (Kfam H M n)) := by
  intro n' hq'
  by_cases h0 : n' = 0
  · subst h0
    rw [map_zero, LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  · have h1 := alpha_le H M ⟨h0, hq'⟩
    have h2 := rank_add_kerdim H M n
    have h3 := rank_add_kerdim H M n'
    omega

/-- A real point `(1, t, m)`, `t² + |m|² = 1`, of maximal rank. -/
theorem exists_real_max :
    ∃ t : ℝ, ∃ m : Octonion, t ^ 2 + octNormSq m = 1 ∧ kerdim H M (realVec t m) = alpha H M := by
  obtain ⟨n, hn, hk⟩ := alpha_spec H M
  obtain ⟨v, hv, hle⟩ := exists_real_point (Kfam H M) hn.1 hn.2
  let m : Octonion := (Prod.mk (quatOf (v 2) (v 3) (v 4) (v 5)) (quatOf (v 6) (v 7) (v 8) (v 9)) :
    Quaternion ℝ × Quaternion ℝ)
  have hvec : realVec (v 1) m = fun k => (v k : ℂ) := by
    funext k
    fin_cases k <;> simp [realVec, octCoord, m, quatOf, hv.1] <;> rfl
  refine ⟨v 1, m, ?_, ?_⟩
  · rw [octNormSq_eq_coords]
    have h2 := hv.2
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hv.1] at h2
    simp only [m, quatOf]
    norm_num at h2 ⊢
    linarith
  · rw [hvec]
    have h1 := alpha_le H M (nullNZ_of_realUnit hv)
    have h2 := rank_add_kerdim H M n
    have h3 := rank_add_kerdim H M (fun k => (v k : ℂ))
    omega

/-! ### Column spans over `R_n` -/

theorem finrank_sup_le {ι : Type*} (s : Finset ι) (U : ι → Submodule ℂ Spinor) :
    finrank ℂ ↥(s.sup U : Submodule ℂ Spinor) ≤ ∑ i ∈ s, finrank ℂ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem bddAbove_muSet : BddAbove (muSet H M) :=
  ⟨H.j, by rintro _ ⟨n, ξ, -, rfl⟩; exact colRank_le H _⟩

/-- The columns of elements of `R_n` (at a point of maximal rank) span at most `α μ`. -/
theorem colspan_bound {n : SpinVec} (hn : NullNZ n) (hk : kerdim H M n = alpha H M)
    {P : Type*} (c : P → Spinor)
    (hc : ∀ p, ∃ ξ : Rsp H, Kfam H M n ξ = 0 ∧ ∃ s, (ξ : Cols H) s = c p) :
    finrank ℂ (Submodule.span ℂ (Set.range c)) ≤ alpha H M * mu H M := by
  classical
  let Kn : Submodule ℂ (Cols H) := (LinearMap.ker (Kfam H M n)).map (Rsp H).subtype
  have hKn : finrank ℂ Kn = alpha H M := by
    rw [← hk]; exact Submodule.finrank_map_subtype_eq _ _
  let B := Module.finBasis ℂ Kn
  let U : Fin (finrank ℂ Kn) → Submodule ℂ Spinor :=
    fun l => Submodule.span ℂ (Set.range ((B l : Cols H)))
  have hmem : ∀ x : Kn, ∀ s, (x : Cols H) s ∈ Finset.univ.sup U := by
    intro x s
    rw [← B.sum_repr x]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Finset.le_sup (f := U) (Finset.mem_univ l) (Submodule.subset_span ⟨s, rfl⟩)
  have hle : Submodule.span ℂ (Set.range c) ≤ Finset.univ.sup U := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    obtain ⟨ξ, hξ, s, hs⟩ := hc p
    rw [← hs]
    exact hmem ⟨(ξ : Cols H), ⟨ξ, hξ, rfl⟩⟩ s
  have h1 := (Submodule.finrank_mono hle).trans (finrank_sup_le Finset.univ U)
  have h2 : ∀ l, finrank ℂ (U l) ≤ mu H M := by
    intro l
    apply le_csSup (bddAbove_muSet H M)
    obtain ⟨ξ, hξ, hξe⟩ := (B l).2
    refine ⟨n, ξ, ⟨hn, hk, hξ, ?_⟩, ?_⟩
    · intro h0
      apply B.ne_zero l
      apply Subtype.ext
      rw [← hξe, h0]; rfl
    · show finrank ℂ (Submodule.span ℂ (Set.range (ξ : Cols H))) = _
      rw [show (ξ : Cols H) = (B l : Cols H) from hξe]
  have h3 : ∑ l, finrank ℂ (U l) ≤ ∑ _l : Fin (finrank ℂ Kn), mu H M :=
    Finset.sum_le_sum fun l _ => h2 l
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have h4 : finrank ℂ Kn * mu H M = alpha H M * mu H M := by rw [hKn]
  exact h1.trans (h3.trans h4.le)

/-- Inequality (I2) from (♠): `c ≤ α μ` whenever every real point `(1, 𝐧)`, `𝐧 ∈ S⁸`, gives
`c ≤ dim span c_{is}`. -/
theorem ineq_two (hM : M.MatchesGamma) (c : ℕ)
    (hc : ∀ t m, t ^ 2 + octNormSq m = 1 →
      c ≤ finrank ℂ (Submodule.span ℂ (Set.range (cvec H t m)))) :
    c ≤ alpha H M * mu H M := by
  obtain ⟨t, m, htm, hk⟩ := exists_real_max H M
  have hn : NullNZ (realVec t m) := by
    refine ⟨fun h => ?_, ?_⟩
    · have := congrFun h 0; simp [realVec] at this
    · -- `realVec t m` is null since `t² + |m|² = 1`
      simp only [qform, realVec, Fin.cons_zero, Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h8 : ∑ i : Fin 8, ((octCoord m i : ℝ) : ℂ) ^ 2 = ((octNormSq m : ℝ) : ℂ) := by
        rw [octNormSq_eq_coords]; simp [octCoord, Fin.sum_univ_succ]; ring
      rw [h8]
      have : ((t : ℂ) ^ 2 + ((octNormSq m : ℝ) : ℂ)) = 1 := by exact_mod_cast htm
      linear_combination -this
  refine (hc t m htm).trans (colspan_bound H M hn hk (cvec H t m) ?_)
  intro p
  refine ⟨⟨xiLin H (fun a => H.β (qU t m) (qB t m) p.1 a), ⟨_, rfl⟩⟩, ?_, p.2, ?_⟩
  · funext s
    rw [Kfam_apply, Kfull_apply]
    have : (xiLin H (fun a => H.β (qU t m) (qB t m) p.1 a)) s = cvec H t m (p.1, s) := by
      funext k; simp [xiLin, cvec, Matrix.mul_apply]
    simp only [this]
    exact spade_mem H t m M hM htm (p.1, s)
  · funext k; simp [xiLin, cvec, Matrix.mul_apply]

/-! ### The annihilator -/

theorem qform_of_mem_annS {ξ : Cols H} (hξ : ξ ≠ 0) {a : SpinVec} (ha : a ∈ annS H M ξ) :
    qform a = 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hξ
  have h0 : M.act a (ξ s) = 0 := by
    have := congrFun (show Kfull H M a ξ = 0 from ha) s
    simpa [Kfull_apply] using this
  have := M.clifford a (ξ s)
  rw [h0, map_zero] at this
  exact (smul_eq_zero.mp this.symm).resolve_right hs

theorem annS_isotropic {ξ : Cols H} (hξ : ξ ≠ 0) :
    ∀ a ∈ annS H M ξ, ∀ b ∈ annS H M ξ, polar a b = 0 := by
  intro a ha b hb
  have h := qform_add a b
  rw [qform_of_mem_annS H M hξ ha, qform_of_mem_annS H M hξ hb,
    qform_of_mem_annS H M hξ ((annS H M ξ).add_mem ha hb)] at h
  have : (2 : ℂ) * polar a b = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem coe_ne_zero {ξ : Rsp H} (h : ξ ≠ 0) : (ξ : Cols H) ≠ 0 := fun h0 => h (Subtype.ext h0)

theorem annS_bounds {n : SpinVec} {ξ : Rsp H} (hI : Inc H M n ξ) :
    1 ≤ finrank ℂ (annS H M (ξ : Cols H)) ∧ finrank ℂ (annS H M (ξ : Cols H)) ≤ 5 := by
  refine ⟨?_, finrank_le_five_of_isotropic _ (annS_isotropic H M (coe_ne_zero H hI.2.2.2))⟩
  have hn : n ∈ annS H M (ξ : Cols H) := by
    show Kfull H M n ξ = 0
    exact hI.2.2.1
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Submodule.finrank_eq_zero] at h0
  rw [h0] at hn
  exact hI.1.1 ((Submodule.mem_bot ℂ).mp hn)

/-! ### Inequality (I1): the tangent form -/

theorem finrank_perp {n : SpinVec} (hn : n ≠ 0) :
    finrank ℂ (LinearMap.ker (polarB n)) = 9 := by
  have h := LinearMap.finrank_range_add_finrank_ker (polarB n)
  have hr : finrank ℂ (LinearMap.range (polarB n)) = 1 := by
    apply le_antisymm
    · have := Submodule.finrank_le (LinearMap.range (polarB n))
      simpa using this
    · rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
      apply hn
      exact polarB_nondeg.1 n (fun x => by rw [h0]; rfl)
  have h10 : finrank ℂ SpinVec = 10 := by simp
  omega

theorem ineq_one {n : SpinVec} {ξ : Rsp H} (hI : Inc H M n ξ) :
    9 + alpha H M ≤ rho H + finrank ℂ (annS H M (ξ : Cols H)) := by
  obtain ⟨hn, hk, hξ, -⟩ := hI
  let P := LinearMap.ker (polarB n)
  let h : P →ₗ[ℂ] Cols H := ((Kfull H M).flip (ξ : Cols H)).domRestrict P
  have hrange : LinearMap.range h ≤ LinearMap.range (Kfam H M n) := by
    rintro _ ⟨x, rfl⟩
    have hp : polar n x = 0 := x.2
    have := tangent_lift (Kfam H M) hn.1 hn.2 (hmax H M hk) hp hξ
    exact this
  have hker : finrank ℂ (LinearMap.ker h) ≤ finrank ℂ (annS H M (ξ : Cols H)) := by
    have hle : (LinearMap.ker h).map P.subtype ≤ annS H M (ξ : Cols H) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have := Submodule.finrank_mono hle
    rwa [Submodule.finrank_map_subtype_eq] at this
  have h1 := LinearMap.finrank_range_add_finrank_ker h
  rw [finrank_perp hn.1] at h1
  have h2 := Submodule.finrank_mono hrange
  have h3 := rank_add_kerdim H M n
  omega

/-! ### Inequality (I3): fact (iv) -/

theorem exists_sub_finrank (A : Submodule ℂ SpinVec) {k : ℕ} (hk : k ≤ finrank ℂ A) :
    ∃ A' ≤ A, finrank ℂ A' = k := by
  let B := Module.finBasis ℂ A
  let f : Fin k → SpinVec := fun i => (B (Fin.castLE hk i) : SpinVec)
  have hf : LinearIndependent ℂ f :=
    (B.linearIndependent.comp _ (Fin.castLE_injective hk)).map' A.subtype (Submodule.ker_subtype _)
  refine ⟨Submodule.span ℂ (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (B _).2
  · rw [finrank_span_eq_card hf, Fintype.card_fin]

theorem ineq_three (hIV : M.FactIV) {n : SpinVec} {ξ : Rsp H} (hI : Inc H M n ξ) {ν : ℕ}
    (hν : ν ≤ finrank ℂ (annS H M (ξ : Cols H))) :
    colRank H (ξ : Cols H) ≤ 2 ^ (4 - ν) := by
  set A := annS H M (ξ : Cols H)
  obtain ⟨A', hA', hdim⟩ := exists_sub_finrank A (k := min (finrank ℂ A) 4) (min_le_left _ _)
  have hiso := annS_isotropic H M (coe_ne_zero H hI.2.2.2)
  have hIV' := hIV A' (fun a ha b hb => hiso a (hA' ha) b (hA' hb)) (by rw [hdim]; exact min_le_right _ _)
  have hle : Submodule.span ℂ (Set.range (ξ : Cols H)) ≤
      (⨅ a : A', LinearMap.ker (M.act (a : SpinVec)) : Submodule ℂ Spinor) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker]
    intro a
    have : Kfull H M a ξ = 0 := hA' a.2
    simpa [Kfull_apply] using congrFun this s
  have h1 := (Submodule.finrank_mono hle).trans hIV'
  rw [hdim] at h1
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  omega

/-! ### Assembly -/

theorem inc_nonempty (h1 : 1 ≤ alpha H M) : ∃ n ξ, Inc H M n ξ := by
  obtain ⟨n, hn, hk⟩ := alpha_spec H M
  have hpos : LinearMap.ker (Kfam H M n) ≠ ⊥ := by
    intro h0
    have : kerdim H M n = 0 := by
      show finrank ℂ (LinearMap.ker (Kfam H M n)) = 0
      rw [h0, finrank_bot]
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  exact ⟨n, x, hn, hk, hx, hx0⟩

/-- The inputs of the case analysis, from the spinor facts used there. -/
theorem rows_inputs (hM : M.MatchesGamma) (hIV : M.FactIV) (c : ℕ) (hc0 : 1 ≤ c)
    (hc : ∀ t m, t ^ 2 + octNormSq m = 1 →
      c ≤ finrank ℂ (Submodule.span ℂ (Set.range (cvec H t m)))) :
    mu H M ≤ H.j ∧ 1 ≤ nu H M ∧ nu H M ≤ 5 ∧ mu H M ≤ 2 ^ (4 - nu H M) ∧
      9 + alpha H M ≤ rho H + nu H M ∧ c ≤ alpha H M * mu H M := by
  have h2 := ineq_two H M hM c hc
  have hα : 1 ≤ alpha H M := by
    rcases Nat.eq_zero_or_pos (alpha H M) with h | h
    · rw [h, zero_mul] at h2; omega
    · exact h
  obtain ⟨n0, ξ0, hI0⟩ := inc_nonempty H M hα
  obtain ⟨n1, ξ1, hI1, hμ⟩ : mu H M ∈ muSet H M :=
    Nat.sSup_mem ⟨_, n0, ξ0, hI0, rfl⟩ (bddAbove_muSet H M)
  obtain ⟨n2, ξ2, hI2, hν⟩ : nu H M ∈ nuSet H M := Nat.sInf_mem ⟨_, n0, ξ0, hI0, rfl⟩
  have hνle : nu H M ≤ finrank ℂ (annS H M (ξ1 : Cols H)) := Nat.sInf_le ⟨n1, ξ1, hI1, rfl⟩
  have hb := annS_bounds H M hI2
  refine ⟨?_, ?_, ?_, ?_, ?_, h2⟩
  · rw [← hμ]; exact colRank_le H _
  · rw [← hν]; exact hb.1
  · rw [← hν]; exact hb.2
  · rw [← hμ]; exact ineq_three H M hIV hI1 hνle
  · rw [← hν]; exact ineq_one H M hI2

end lemmas

/-- Steps 6–8 (complex), from the spinor facts and step 7 (`CodimTwo`). -/
theorem rowsBound_of_spinorFacts (hS : SpinorFacts) (hC : CodimTwo) : RowsBound := by
  obtain ⟨M, hM, hI, hII, hIII, hIV⟩ := hS
  intro H hj
  obtain ⟨hμj, hν1, hν5, hμν, h1, h2⟩ :=
    rows_inputs H M hM hIV 4 (by norm_num) (fun t m h => spade_dim H t m)
  have h4 := hC H M hM hI hII hIII hIV hj
  have := cases_complex H.j (rho H) (alpha H M) (mu H M) (nu H M) hj hμj hν1 hν5 hμν h1 h2 h4
  have := rho_le H
  omega

/-- The real analogue in Proposition 7.1: `j + m ≥ 14`. -/
theorem realRowsBound_of_spinorFacts (hS : SpinorFacts) (hC : CodimTwo) : RealRowsBound := by
  obtain ⟨M, hM, hI, hII, hIII, hIV⟩ := hS
  intro H hr hj
  obtain ⟨hμj, hν1, hν5, hμν, h1, h2⟩ :=
    rows_inputs H M hM hIV 8 (by norm_num) (fun t m h => spade_dim_real H t m hr)
  have h4 := hC H M hM hI hII hIII hIV hj
  have := cases_real H.j (rho H) (alpha H M) (mu H M) (nu H M) hj hμj hν1 hν5 hμν h1 h2 h4
  have := rho_le H
  omega

end FiniteMemory.Twelve.Rows
