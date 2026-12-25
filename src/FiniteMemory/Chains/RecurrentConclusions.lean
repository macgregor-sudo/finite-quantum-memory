module

public import FiniteMemory.Chains.AdjointSupport
public import FiniteMemory.Chains.FutureTrace
public import FiniteMemory.Chains.RecurrentSupport

@[expose] public section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
open Filter Topology

namespace FiniteMemory.Chains

/-- An isometric frame of full support rank determines the support projection
independently of the chosen basis. -/
theorem supportProjection_unique {d : ℕ} {X : Square d} (hX : X.PosSemidef)
    (J K : Rect d X.rank) (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1)
    (hXJ : J * (Jᴴ * X * J) * Jᴴ = X) (hXK : K * (Kᴴ * X * K) * Kᴴ = X) :
    J * Jᴴ = K * Kᴴ := by
  have hmul (A B : Rect d X.rank) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
      (hXA : A * (Aᴴ * X * A) * Aᴴ = X) (hXB : B * (Bᴴ * X * B) * Bᴴ = X) :
      (A*Aᴴ)*(B*Bᴴ) = B*Bᴴ := by
    let Y := Bᴴ * X * B
    have hYi : IsUnit Y := (compression_posDef_of_reconstruct hX B hXB).isUnit
    have hYmul : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hYi)
    have hBY : X * B * Y⁻¹ = B := by
      calc
        _ = (B * Y * Bᴴ) * B * Y⁻¹ :=
          congrArg (fun Z : Square d => Z * B * Y⁻¹) hXB.symm
        _ = B * (Y * ((Bᴴ*B) * Y⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hB, Matrix.one_mul, hYmul, Matrix.mul_one]
    have hAX : (A*Aᴴ)*X = X := by
      have h := frame_complement_trace_zero A hA hXA
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
      exact h.symm
    have hAB : (A*Aᴴ)*B = B := calc
      _ = (A*Aᴴ)*(X*B*Y⁻¹) := by rw [hBY]
      _ = ((A*Aᴴ)*X)*B*Y⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hAX, hBY]
    simpa only [Matrix.mul_assoc] using congrArg (fun Z => Z*Bᴴ) hAB
  have h₁ := hmul J K hJ hK hXJ hXK
  have h₂ := congrArg Matrix.conjTranspose (hmul K J hK hJ hXK hXJ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h₂
  exact h₁.symm.trans h₂ |>.symm

/-- The recurrent support projections converge in the ambient matrix operator
norm along the same returning indices. -/
theorem exists_recurrent_supportProjection_limit {A : Type*} [Fintype A] {d : ℕ}
    (p : WordLaw A) (hs : p.Stationary) (hstream : (stationaryStreamSet p d).Nonempty) :
    ∃ R ∈ twoSidedSet p d, ∃ (m : ℕ → ℕ) (J : ℕ → Rect d (R.1 0).rank) (K : Rect d (R.1 0).rank),
      StrictMono m ∧ Tendsto (fun n => (twoSidedShift^[6])^[m n] R) atTop (𝓝 R) ∧
      Tendsto (fun n => J n * (J n)ᴴ) atTop (𝓝 (K*Kᴴ)) ∧
      Kᴴ * K = 1 ∧ K * (Kᴴ * R.1 0 * K) * Kᴴ = R.1 0 ∧
      ∀ n, (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * R.1 (6*m n:ℕ) * J n) * (J n)ᴴ = R.1 (6*m n:ℕ) := by
  obtain ⟨R, hR, m, J, K, hm, hret, hJK, hK, hKRec, hJ⟩ :=
    exists_recurrentCutSupport_of_stream p hs hstream
  have hproj : Continuous (fun V : Rect d (R.1 0).rank => V*Vᴴ) := by fun_prop
  exact ⟨R, hR, m, J, K, hm, hret, (hproj.tendsto K).comp hJK, hK, hKRec, hJ⟩

/-- The map of every letter or word carries the whole source support corner into the future
support corner, with no positivity restriction on the source matrix. -/
theorem branch_preserves_supportCorners {d r s : ℕ} {σ τ : Square d}
    (K : Rect d r) (J : Rect d s) (hK : Kᴴ * K = 1) (hJ : Jᴴ * J = 1)
    (hKRec : K * (Kᴴ * σ * K) * Kᴴ = σ) (hJRec : J * (Jᴴ * τ * J) * Jᴴ = τ)
    {μ : ℝ} (hμ : 0 < μ) (hLower : (Kᴴ * σ * K - (μ : ℂ) • (1 : Square r)).PosSemidef)
    (T : RectCPMap d d) (hσ : σ.PosSemidef) (hdom : (τ-T σ).PosSemidef)
    (X : Square d) (hX : K * (Kᴴ * X * K) * Kᴴ = X) :
    J * (Jᴴ * T X * J) * Jᴴ = T X := by
  let Q := J*Jᴴ
  have hQ (Y : Square d) : J * (Jᴴ * Y * J) * Jᴴ = Q*Y*Q := by simp only [Q, Matrix.mul_assoc]
  have hz := cutAdjoint_kernel_complement K J hJ hKRec hJRec hμ hLower T hσ hdom
  apply rectangular_trace_pairing_separates
  intro Y
  have he := congrArg (fun W : Square r => Matrix.trace ((Kᴴ*X*K)*W))
    (cutAdjoint_drop_complement K J hK hJ T hz Y)
  rw [cutAdjoint_trace K hX, cutAdjoint_trace K hX, hQ] at he
  rw [hQ, Matrix.trace_mul_comm (Q*T X*Q) Y, Matrix.trace_mul_comm (T X) Y]
  calc
    Matrix.trace (Y*(Q*T X*Q)) = Matrix.trace ((Y*Q*T X)*Q) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Q*(Y*Q*T X)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Q*Y*Q)*T X) := by simp only [Matrix.mul_assoc]
    _ = _ := he

/-- A two-sided normalized LPS has exact support-corner invariance
for every word at every position. -/
theorem biWordCP_preserves_supportCorners {A : Type*} [Fintype A] {d : ℕ} {p : WordLaw A}
    (R : TwoSidedChoiData A d) (hR : R ∈ twoSidedSet p d) (s : ℤ) (w : List A)
    (K : FaithfulSupport (R.1 s)) (J : FaithfulSupport (R.1 (s+(w.length:ℤ))))
    (X : Square d) (hX : K.embedding * (K.embeddingᴴ * X * K.embedding) * K.embeddingᴴ = X) :
    J.embedding * (J.embeddingᴴ * biWordCP R hR.1 s w X * J.embedding) * J.embeddingᴴ =
      biWordCP R hR.1 s w X :=
  branch_preserves_supportCorners K.embedding J.embedding K.isometry J.isometry
    K.reconstruct J.reconstruct K.gap_pos K.lower _ (hR.1.1 s).1 (biWordCP_dominated hR s w) X hX

end FiniteMemory.Chains
