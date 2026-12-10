module

public import FiniteMemory.Chains.RecurrentConclusions
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Filter Topology

namespace FiniteMemory.Chains

def selectionMatrix {d r : ℕ} (e : Fin r ↪ Fin d) : Rect d r :=
  (1 : Square d).submatrix id e

private theorem mul_selectionMatrix {d r : ℕ} (W : Square d) (e : Fin r ↪ Fin d) :
    W * selectionMatrix e = W.submatrix id e := by
  ext i j
  change (∑ k, W i k * (1 : Square d) k (e j)) = W i (e j)
  simp [Matrix.one_apply, mul_ite]

/-- Extend the columns of a rectangular isometry to one square unitary. -/
theorem exists_unitary_extension {d r : ℕ} (J : Rect d r) (hJ : Jᴴ*J = 1)
    (e : Fin r ↪ Fin d) : ∃ W : Square d, Wᴴ*W = 1 ∧ W * selectionMatrix e = J := by
  classical
  let H := EuclideanSpace ℂ (Fin d)
  let col (j : Fin r) : H := WithLp.toLp 2 (J.col j)
  have hcol : Orthonormal ℂ col := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪WithLp.toLp 2 (Jᵀ i), WithLp.toLp 2 (Jᵀ j)⟫_ℂ = _
    rw [inner_matrix_col_col, hJ, Matrix.one_apply]
  let s : Set (Fin d) := Set.range e
  let e' : Fin r ≃ s := Equiv.ofInjective e e.injective
  let v (i : Fin d) : H := if hi : i ∈ s then col (e'.symm ⟨i,hi⟩) else 0
  have hV : s.domRestrict v = col ∘ e'.symm := by
    funext i
    exact dite_eq_left i.property
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [hV]
    exact hcol.comp _ e'.symm.injective
  have hdim : Module.finrank ℂ H = Fintype.card (Fin d) :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hdim
  let W : Square d := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b
  refine ⟨W, (EuclideanSpace.basisFun _ _).toMatrix_orthonormalBasis_conjTranspose_mul_self b, ?_⟩
  rw [mul_selectionMatrix]
  ext i j
  have he : e j ∈ s := ⟨j,rfl⟩
  have h : b (e j) = col j := by
    rw [hb _ he]
    change (if hi : e j ∈ s then col (e'.symm ⟨e j,hi⟩) else 0) = _
    rw [dite_eq_left he]
    exact congrArg col (e'.symm_apply_apply j)
  change (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b i (e j) = J i j
  rw [Module.Basis.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin d) ℂ).repr (b (e j)) i = _
  rw [h]
  rfl

/-- Passing to a common subsequence of ambient unitary completions aligns
returning support frames by unitaries tending to the ambient identity. -/
theorem exists_unitaries_of_convergent_frames {d r : ℕ} (hr : r ≤ d)
    (J : ℕ → Rect d r) (K : Rect d r) (hJK : Tendsto J atTop (𝓝 K))
    (hJ : ∀ n, (J n)ᴴ * J n = 1) :
    ∃ (i : ℕ → ℕ) (U : ℕ → Square d), StrictMono i ∧ Tendsto U atTop (𝓝 1) ∧
      ∀ n, (U n)ᴴ * U n = 1 ∧ U n * K = J (i n) := by
  let e := Fin.castLEEmb hr
  choose W hW hWJ using fun n => exists_unitary_extension (J n) (hJ n) e
  let _ : FirstCountableTopology (Square d) := by
    change FirstCountableTopology (Fin d → Fin d → ℂ)
    infer_instance
  obtain ⟨V, hV, i, hi, hlim⟩ := (isCompact_rectangularIsometries d d).tendsto_subseq hW
  change Vᴴ * V = 1 at hV
  have hVV : V * Vᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mpr hV
  have hKV : V * selectionMatrix e = K := by
    have hc : Continuous (fun W : Square d => W * selectionMatrix e) := by fun_prop
    have hl := (hc.tendsto V).comp hlim
    change Tendsto (fun n => W (i n) * selectionMatrix e) atTop (𝓝 (V * selectionMatrix e)) at hl
    simp only [hWJ] at hl
    exact tendsto_nhds_unique hl (hJK.comp hi.tendsto_atTop)
  let U (n : ℕ) := W (i n) * Vᴴ
  have hUc : Continuous (fun W : Square d => W * Vᴴ) := by fun_prop
  have hU : Tendsto U atTop (𝓝 1) := by
    have h := (hUc.tendsto V).comp hlim
    change Tendsto U atTop (𝓝 (V*Vᴴ)) at h
    rwa [hVV] at h
  refine ⟨i, U, hi, hU, fun n => ⟨?_, ?_⟩⟩
  · rw [show U n = W (i n) * Vᴴ from rfl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      _ = V * ((W (i n))ᴴ * W (i n)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one, hVV]
  · rw [show U n = W (i n) * Vᴴ from rfl, ← hKV]
    calc
      _ = W (i n) * (Vᴴ * V) * selectionMatrix e := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one, hWJ]

/-- The qualitative ambient unitary alignment of the recurrent support
projections, on the same strictly increasing sequence of returns. -/
theorem exists_recurrent_support_unitaries {A : Type*} [Fintype A] {d : ℕ}
    (p : WordLaw A) (hs : p.Stationary) (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ R ∈ twoSidedSet p d, ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank)
      (K : Rect d (R.1 0).rank) (U : ℕ → Square d),
      StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
      Tendsto U atTop (𝓝 1) ∧ Kᴴ * K = 1 ∧ K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0 ∧
      ∀ n, (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ) ∧
        (U n)ᴴ * U n = 1 ∧ U n * (K*Kᴴ) * (U n)ᴴ = J n * (J n)ᴴ := by
  obtain ⟨R, hR, m, J, K, hm, hret, hJK, hK, hKRec, hJ⟩ :=
    exists_recurrentCutSupport_of_stream p hs hstream
  obtain ⟨i, U, hi, hUl, hU⟩ := exists_unitaries_of_convergent_frames
    ((R.1 0).rank_le_height) J K hJK (fun n => (hJ n).1)
  refine ⟨R, hR, m ∘ i, J ∘ i, K, U, hm.comp hi, hret.comp hi.tendsto_atTop, hUl, hK, hKRec, fun n =>
    ⟨(hJ _).1, (hJ _).2, (hU n).1, ?_⟩⟩
  change U n * (K*Kᴴ) * (U n)ᴴ = J (i n) * (J (i n))ᴴ
  calc
    _ = (U n * K) * (U n * K)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [(hU n).2]

end FiniteMemory.Chains
