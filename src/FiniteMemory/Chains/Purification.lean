module

public import FiniteMemory.Chains.Defs

@[expose] public section

open scoped BigOperators ComplexOrder Matrix

namespace FiniteMemory.Chains

theorem rectKrausAction_ofFn {m n r : ℕ} (K : Fin r → Rect m n) (X : Square n) :
    AlbertSequential.rectangularKrausAction (List.ofFn K) X = ∑ i, K i * X * (K i)ᴴ := by
  simp [AlbertSequential.rectangularKrausAction, List.map_ofFn, List.sum_ofFn]

namespace OpenLPS

variable {A : Type*} {L : ℕ} {D : Bonds L}

noncomputable def toPositiveEndChain (P : OpenLPS A D) : PositiveEndChain A D where
  start := P.left * P.leftᴴ
  start_positive := Matrix.posSemidef_self_mul_conjTranspose _
  finish := P.rightᴴ * P.right
  finish_positive := Matrix.posSemidef_conjTranspose_mul_self _
  site t a := RectCPMap.ofKraus (List.ofFn (P.tensor t a))

abbrev PartialAncilla (P : OpenLPS A D) (n : ℕ) (hn : n ≤ L) :=
  (i : Fin n) → Fin (P.ancilla (Fin.castLE hn i))

def transfer (P : OpenLPS A D) (w : Word A L) :
    (n : ℕ) → (hn : n ≤ L) → P.PartialAncilla n hn →
      Rect (D.dim ⟨n, Nat.lt_succ_of_le hn⟩) P.leftAncilla
  | 0, _, _ => P.left
  | n+1, hn, i =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let X : Rect (D.dim t.castSucc) P.leftAncilla :=
      transfer P w n (Nat.le_of_succ_le hn) (Fin.init i)
    P.tensor t (w t) (i (Fin.last n)) * X

theorem transfer_eq_runSites (P : OpenLPS A D) (w : Word A L) (ι : ∀ t, Fin (P.ancilla t))
    (n : ℕ) (hn : n ≤ L) :
    P.transfer w n hn (fun i => ι (Fin.castLE hn i)) =
      runSites (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
        (fun t X => P.tensor t (w t) (ι t) * X) n hn := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    change P.tensor t (w t) (ι t) * (show Rect (D.dim t.castSucc) P.leftAncilla from
      P.transfer w n (Nat.le_of_succ_le hn) (fun i => ι (Fin.castLE (Nat.le_of_succ_le hn) i))) =
        P.tensor t (w t) (ι t) * _
    rw [ih]

theorem reached_eq_gram_sum (P : OpenLPS A D) (w : Word A L) (n : ℕ) (hn : n ≤ L) :
    P.toPositiveEndChain.reached w n hn =
      ∑ i : P.PartialAncilla n hn, P.transfer w n hn i * (P.transfer w n hn i)ᴴ := by
  induction n with
  | zero =>
    rw [Finset.univ_unique, Finset.sum_singleton]
    rfl
  | succ n ih =>
    let t : Fin L := ⟨n, Nat.lt_of_succ_le hn⟩
    let K := P.tensor t (w t)
    change AlbertSequential.rectangularKrausAction (List.ofFn K)
        (P.toPositiveEndChain.reached w n (Nat.le_of_succ_le hn)) = _
    rw [rectKrausAction_ofFn, ih]
    let F (i : Fin (n+1)) := Fin (P.ancilla (Fin.castLE hn i))
    let g (i : P.PartialAncilla (n+1) hn) := P.transfer w (n+1) hn i * (P.transfer w (n+1) hn i)ᴴ
    change _ = ∑ i, g i
    rw [← (Fin.snocEquiv F).sum_comp g, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, Fin.snocEquiv_apply, transfer, Fin.snoc_last, Fin.init_snoc,
      Matrix.conjTranspose_mul]
    simp only [K, Matrix.mul_assoc]
    rfl

private theorem full_transfer_eq (P : OpenLPS A D) (w : Word A L) (i : ∀ t, Fin (P.ancilla t)) :
    (P.transfer w L le_rfl (fun t => i (Fin.castLE le_rfl t)) :
        Rect (D.dim (Fin.last L)) P.leftAncilla) =
      runSitesLast (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
        (fun t X => P.tensor t (w t) (i t) * X) :=
  P.transfer_eq_runSites w i L le_rfl

theorem reachedLast_eq_gram_sum (P : OpenLPS A D) (w : Word A L) :
    P.toPositiveEndChain.reachedLast w =
      ∑ i : (∀ t : Fin L, Fin (P.ancilla t)),
        let X := runSitesLast (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
          (fun t X => P.tensor t (w t) (i t) * X)
        X * Xᴴ := by
  let T : (∀ t : Fin L, Fin (P.ancilla t)) → Rect (D.dim (Fin.last L)) P.leftAncilla :=
    fun i => runSitesLast (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
      (fun t X => P.tensor t (w t) (i t) * X)
  have he : ∀ i : (∀ t : Fin L, Fin (P.ancilla t)), (fun t => i (Fin.castLE (show L ≤ L from le_rfl) t)) = i := by
    intro i
    funext t
    rfl
  have hsum : P.toPositiveEndChain.reachedLast w =
      ∑ i : (∀ t : Fin L, Fin (P.ancilla t)), T i * (T i)ᴴ := by
    change (P.toPositiveEndChain.reached w L le_rfl :
      Square (D.dim (Fin.last L))) = _
    rw [P.reached_eq_gram_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := P.full_transfer_eq w i
    rw [he i] at h
    change _ = T i * (T i)ᴴ
    rw [h]
  exact hsum

theorem diagonal_eq_trace (P : OpenLPS A D) (w : Word A L) :
    P.operator w w =
      Matrix.trace (P.toPositiveEndChain.finish * P.toPositiveEndChain.reachedLast w) := by
  let F := fun (i : ∀ t : Fin L, Fin (P.ancilla t)) =>
    runSitesLast (V := fun t => Rect (D.dim t) P.leftAncilla) P.left
      (fun t X => P.tensor t (w t) (i t) * X)
  rw [P.reachedLast_eq_gram_sum]
  change (∑ i : P.AncillaIndex, P.amplitude w i * star (P.amplitude w i)) =
    Matrix.trace (P.rightᴴ * P.right * ∑ i, F i * (F i)ᴴ)
  rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, OpenLPS.amplitude]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he : Matrix.trace (P.rightᴴ * P.right * (F i * (F i)ᴴ)) =
      Matrix.trace ((P.right * F i) * (P.right * F i)ᴴ) := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Matrix.trace (P.rightᴴ * ((P.right * F i) * (F i)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((P.right * F i) * (F i)ᴴ) * P.rightᴴ) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc]
  rw [he, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- LPS in Kraus form give LPS in CP form with the same rectangular bond dimensions. -/
theorem toPositiveEndChain_reproduces (P : OpenLPS A D) {p : Word A L → ℝ} (h : P.Reproduces p) :
    P.toPositiveEndChain.Reproduces p := by
  intro w
  have hw := congrArg Complex.re (h w)
  rw [P.diagonal_eq_trace] at hw
  exact hw

end OpenLPS
end FiniteMemory.Chains
