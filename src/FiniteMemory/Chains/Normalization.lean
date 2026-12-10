module

public import FiniteMemory.Chains.GaugeSite
public import FiniteMemory.Chains.Forward
public import FiniteMemory.Core.PairingRank

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains.PositiveEndChain

open AlbertSequential

section

variable {A : Type*} [Fintype A] {L : ℕ} {D : Bonds L}

/-- Backward effects are propagated from the final PSD end by the summed adjoint letters. -/
noncomputable def effectAt (C : PositiveEndChain A D) (j : Fin (L+1)) :
    {X : Square (D.dim j) // X.PosSemidef} :=
  if h : j.val < L then
    let t : Fin L := ⟨j.val, h⟩
    let B := effectAt C t.succ
    ⟨backwardEffect (C.site t) B.val, backwardEffect_positive (C.site t) B.property⟩
  else by
    have hj : j.val = L := by have := j.isLt; omega
    have he : j = Fin.last L := Fin.ext (hj.trans (Fin.val_last L).symm)
    subst j
    exact ⟨C.finish, C.finish_positive⟩
termination_by L - j.val
decreasing_by simp_wf; omega

theorem effectAt_step (C : PositiveEndChain A D) (t : Fin L) :
    C.effectAt t.castSucc =
      ⟨backwardEffect (C.site t) (C.effectAt t.succ).val,
        backwardEffect_positive (C.site t) (C.effectAt t.succ).property⟩ := by
  rw [effectAt]
  exact dite_eq_left t.isLt

theorem effectAt_last (C : PositiveEndChain A D) :
    C.effectAt (Fin.last L) = ⟨C.finish, C.finish_positive⟩ := by
  rw [effectAt]
  simp [Fin.val_last]

noncomputable def spectralAt (C : PositiveEndChain A D) (j : Fin (L+1)) :
    FiniteSpectralSupport (C.effectAt j).val :=
  finiteSpectralSupport (C.effectAt j).property

noncomputable def spectralRoot {d : ℕ} (B : {X : Square d // X.PosSemidef}) : Square d :=
  (finiteSpectralSupport B.property).root

theorem spectralAt_step_root (C : PositiveEndChain A D) (t : Fin L) :
    (C.spectralAt t.castSucc).root = (finiteSpectralSupport
      (backwardEffect_positive (C.site t) (C.effectAt t.succ).property)).root := by
  let B := C.effectAt t.succ
  let E : {X : Square (D.dim t.castSucc) // X.PosSemidef} :=
    ⟨backwardEffect (C.site t) B.val, backwardEffect_positive (C.site t) B.property⟩
  change spectralRoot (C.effectAt t.castSucc) = spectralRoot E
  exact congrArg spectralRoot (C.effectAt_step t)

def referenceDensity {d : ℕ} (hd : 0 < d) : Square d :=
  Matrix.single ⟨0, hd⟩ ⟨0, hd⟩ 1

theorem referenceDensity_positive {d : ℕ} (hd : 0 < d) :
    (referenceDensity hd).PosSemidef := by
  unfold referenceDensity
  rw [← Matrix.diagonal_single]
  refine Matrix.posSemidef_diagonal_iff.mpr (fun i => ?_)
  by_cases hi : i = ⟨0, hd⟩ <;> simp [hi]

private theorem referenceDensity_trace {d : ℕ} (hd : 0 < d) :
    Matrix.trace (referenceDensity hd) = 1 := Matrix.trace_single_eq_same _ _

section

variable [DecidableEq A]

/-- The normalization procedure preserves every bond dimension and the exact marginal. -/
noncomputable def gauge (C : PositiveEndChain A D) (a₀ : A) : PositiveEndChain A D where
  start := (C.spectralAt 0).root * C.start * (C.spectralAt 0).root
  start_positive := by
    have h := C.start_positive.mul_mul_conjTranspose_same (C.spectralAt 0).root
    simpa only [(C.spectralAt 0).root_hermitian] using h
  finish := 1
  finish_positive := Matrix.PosSemidef.one
  site t a := gaugedLetter (C.site t) (C.effectAt t.succ).property
    (referenceDensity (D.positive t.succ)) (referenceDensity_positive _) a₀ a

theorem gauge_forward (C : PositiveEndChain A D) (a₀ : A) (n : ℕ) (hn : n ≤ L)
    (w : Word A n) :
    let S := C.spectralAt ⟨n, Nat.lt_succ_of_le hn⟩
    (C.gauge a₀).forward n hn w = S.root * C.forward n hn w * S.root := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let X : Square (D.dim t.castSucc) := C.forward n (Nat.le_of_succ_le hn) (Fin.init w)
    let S := C.spectralAt t.succ
    let H := C.spectralAt t.castSucc
    change (C.gauge a₀).site t (w (Fin.last n))
        ((C.gauge a₀).forward n (Nat.le_of_succ_le hn) (Fin.init w)) =
      S.root * C.site t (w (Fin.last n)) X * S.root
    have hi : (C.gauge a₀).forward n (Nat.le_of_succ_le hn) (Fin.init w) =
        H.root * X * H.root := ih _ _
    rw [hi]
    have he := gaugedLetter_intertwines (C.site t) (C.effectAt t.succ).property
      (referenceDensity (D.positive t.succ)) (referenceDensity_positive _)
      a₀ (w (Fin.last n)) X
    rw [show H.root = _ from C.spectralAt_step_root t]
    exact he

theorem gauge_weight (C : PositiveEndChain A D) (a₀ : A) (w : Word A L) :
    (C.gauge a₀).weight w = C.weight w := by
  have hw (K : PositiveEndChain A D) : K.reachedLast w = K.forward L le_rfl w := by
    have h := K.forward_eq_reached w L le_rfl
    have hw' : w ∘ Fin.castLE (show L ≤ L from le_rfl) = w := by
      funext i
      rfl
    rw [hw'] at h
    exact h.symm
  have hg := C.gauge_forward a₀ L le_rfl w
  let S := C.spectralAt (Fin.last L)
  let Y : Square (D.dim (Fin.last L)) := C.forward L le_rfl w
  change (C.gauge a₀).forward L le_rfl w = S.root * Y * S.root at hg
  have hg' : (C.gauge a₀).reachedLast w = S.root * C.reachedLast w * S.root := by
    rw [hw, hg, hw]
  have hs : S.root * S.root = C.finish := by
    rw [S.root_sq]
    exact congrArg Subtype.val C.effectAt_last
  unfold weight
  rw [show (C.gauge a₀).finish = 1 from rfl, Matrix.one_mul, hg',
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hs]

omit [DecidableEq A] in
private theorem effect_total_trace (C : PositiveEndChain A D) (n : ℕ) (hn : n ≤ L) :
    (∑ w : Word A n, Matrix.trace ((C.effectAt ⟨n, Nat.lt_succ_of_le hn⟩).val * C.forward n hn w)) =
      Matrix.trace ((C.effectAt 0).val * C.start) := by
  induction n with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let B := (C.effectAt t.succ).val
    let X : Word A n → Square (D.dim t.castSucc) := C.forward n (Nat.le_of_succ_le hn)
    let f : Word A (n+1) → ℂ := fun w => Matrix.trace (B * C.site t (w (Fin.last n)) (X (Fin.init w)))
    change (∑ w, f w) = _
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp f, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [f, Fin.snocEquiv_apply, Fin.snoc_last, Fin.init_snoc, ← backwardEffect_trace]
    have he : backwardEffect (C.site t) B = (C.effectAt t.castSucc).val :=
      (congrArg Subtype.val (C.effectAt_step t)).symm
    rw [he]
    exact ih (Nat.le_of_succ_le hn)

theorem gauge_normalized (C : PositiveEndChain A D) (a₀ : A)
    (hmass : (∑ w, C.weight w) = 1) : (C.gauge a₀).IsNormalized := by
  refine ⟨?_, rfl, fun t X => ?_⟩
  · have h := C.effect_total_trace L le_rfl
    let S := C.spectralAt 0
    let Y (w : Word A L) : Square (D.dim (Fin.last L)) := C.forward L le_rfl w
    change (∑ w : Word A L, Matrix.trace ((C.effectAt (Fin.last L)).val * Y w)) =
      Matrix.trace ((C.effectAt 0).val * C.start) at h
    change Matrix.trace (S.root * C.start * S.root) = 1
    have he : (∑ w : Word A L, Matrix.trace (C.finish * Y w)) = 1 := by
      have hw (w : Word A L) : Y w = C.reachedLast w := by
        have h := C.forward_eq_reached w L le_rfl
        have he' : w ∘ Fin.castLE (show L ≤ L from le_rfl) = w := by funext i; rfl
        rw [he'] at h
        exact h
      calc
        _ = ∑ w : Word A L, Complex.ofReal (C.weight w) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [hw w]
          have hY : (C.reachedLast w).PosSemidef := C.reached_positive w L le_rfl
          exact (hermitian_pairing_trace_real C.finish_positive.isHermitian hY.isHermitian).symm
        _ = Complex.ofReal (∑ w : Word A L, C.weight w) := (map_sum Complex.ofRealHom _ _).symm
        _ = 1 := by rw [hmass, Complex.ofReal_one]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, S.root_sq, ← h]
    simpa only [effectAt_last] using he
  · exact gaugedLetter_trace_sum (C.site t) (C.effectAt t.succ).property
      (referenceDensity (D.positive t.succ)) (referenceDensity_positive _)
      (referenceDensity_trace _) a₀ X

end

/-- Any LPS in CP form reproducing a marginal admits joint-letter normalization with its own
bond dimensions. -/
theorem exists_normalized_same_bonds (C : PositiveEndChain A D) (P : Distribution (Word A L))
    (hC : C.Reproduces P.mass) :
    ∃ N : PositiveEndChain A D, N.IsNormalized ∧ N.Reproduces P.mass := by
  classical
  change ∀ w, C.weight w = P.mass w at hC
  cases isEmpty_or_nonempty A with
  | inr hA =>
    obtain ⟨a₀⟩ := hA
    refine ⟨C.gauge a₀, C.gauge_normalized a₀ ?_, fun w => ?_⟩
    · simpa only [hC] using P.sum_mass
    · rw [C.gauge_weight, hC]
  | inl hA =>
    cases L with
    | zero =>
      let C' : PositiveEndChain A D :=
        ⟨referenceDensity (D.positive 0), referenceDensity_positive _, 1,
          Matrix.PosSemidef.one, fun t => Fin.elim0 t⟩
      refine ⟨C', ⟨referenceDensity_trace _, rfl, fun t => Fin.elim0 t⟩, ?_⟩
      intro w
      have hw : P w = 1 := by simpa [Finset.univ_unique, show default = w from Subsingleton.elim _ _]
        using P.sum_mass
      rw [hw]
      change (Matrix.trace (1 * referenceDensity (D.positive 0))).re = 1
      rw [Matrix.one_mul, referenceDensity_trace, Complex.one_re]
    | succ n =>
      let _ : IsEmpty (Word A (n+1)) := ⟨fun w => hA.elim (w 0)⟩
      have h := P.sum_mass
      simp at h

end
end FiniteMemory.Chains.PositiveEndChain
