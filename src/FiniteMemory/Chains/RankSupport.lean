module

public import FiniteMemory.Chains.TrajectorySupport
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Sequences

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Filter Topology

namespace FiniteMemory.Chains

/-- An isometric frame for the support of a PSD matrix, with a positive lower
bound on its compression. -/
structure FaithfulSupport {d : ℕ} (X : Square d) where
  rank_positive : 0 < X.rank
  embedding : Rect d X.rank
  isometry : embeddingᴴ * embedding = 1
  reconstruct : embedding * (embeddingᴴ * X * embedding) * embeddingᴴ = X
  gap : ℝ
  gap_pos : 0 < gap
  lower : (embeddingᴴ * X * embedding - (gap : ℂ) • (1 : Square X.rank)).PosSemidef

theorem compression_posDef {d m : ℕ} {X : Square d} {J : Rect d m} {μ : ℝ}
    (hμ : 0 < μ) (h : (Jᴴ * X * J - (μ : ℂ) • (1 : Square m)).PosSemidef) :
    (Jᴴ * X * J).PosDef := by
  have hp : 0 < (μ : ℂ) := lt_of_le_of_ne
    (Complex.nonneg_iff.mpr ⟨hμ.le, by simp⟩)
    (by intro h; exact hμ.ne' (by simpa using (congrArg Complex.re h).symm))
  have hμI := (Matrix.PosDef.one : (1 : Square m).PosDef).smul hp
  have hh := hμI.add_posSemidef h
  convert hh using 1
  abel

theorem exists_faithfulSupport {d : ℕ} (X : Square d) (hX : X.PosSemidef) (hne : X ≠ 0) :
    Nonempty (FaithfulSupport X) := by
  let R := ℝ ∙ X
  have hStar : ∀ Y ∈ R, Yᴴ ∈ R := by
    intro Y hY
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hY
    have hh : (r • X)ᴴ = r • X := by
      ext i j
      have hh := congrFun (congrFun hX.isHermitian.eq i) j
      change star (X j i) = X i j at hh
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply, hh]
    rw [hh]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hKernel : ∀ v : Fin d → ℂ, X *ᵥ v = 0 → ∀ Y ∈ R, Y *ᵥ v = 0 := by
    intro v hv Y hY
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hY
    rw [Matrix.smul_mulVec, hv, smul_zero]
  obtain ⟨m, J, μ, hmpos, _, hi, hμ, hl, hq⟩ :=
    exists_faithful_support_of_commonKernel R hX hne hStar hKernel
  let B := Jᴴ * X * J
  have hJ : J * B * Jᴴ = X := by
    have h := hq X (Submodule.subset_span (Set.mem_singleton _))
    simpa only [matrixCongruence_apply, Matrix.conjTranspose_conjTranspose] using h
  have hL : (B - (μ : ℂ) • (1 : Square m)).PosSemidef := by
    simpa only [B, matrixCongruence_apply, Matrix.conjTranspose_conjTranspose] using hl
  have hp : B.PosDef := compression_posDef hμ hL
  have hm : B.rank = m := by simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit B hp.isUnit
  have hr₁ : X.rank ≤ m := by
    rw [← hJ]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left J B).trans (by simpa using J.rank_le_card_width))
  have hr₂ : m ≤ X.rank := by
    rw [← hm]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have he : m = X.rank := le_antisymm hr₂ hr₁
  subst m
  exact ⟨⟨hmpos, J, hi, hJ, μ, hμ, hL⟩⟩

theorem FaithfulSupport.rank_eventually_eq {d : ℕ} {X : Square d} (S : FaithfulSupport X)
    (u : ℕ → Square d) (hu : Tendsto u atTop (𝓝 X)) (hmax : ∀ n, (u n).rank ≤ X.rank) :
    ∀ᶠ n in atTop, (u n).rank = X.rank := by
  let J := S.embedding
  let f (Y : Square d) : ℂ := Matrix.det (Jᴴ * Y * J)
  have hc : Continuous f := by unfold f; fun_prop
  have hpd := compression_posDef S.gap_pos S.lower
  have hdet : f X ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit).ne_zero
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have he : ∀ᶠ n in atTop, f (u n) ≠ 0 := ((hc.tendsto X).comp hu).eventually (hopen.mem_nhds hdet)
  filter_upwards [he] with n hn
  have hUnit : IsUnit (Jᴴ * u n * J) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  have hRank : (Jᴴ * u n * J).rank = X.rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ hUnit
  have hl : X.rank ≤ (u n).rank := by
    rw [← hRank]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm (hmax n) hl

/-- Rectangular isometries of a fixed shape form a compact set. -/
theorem isCompact_rectangularIsometries (d m : ℕ) :
    IsCompact {J : Rect d m | Jᴴ * J = 1} := by
  let S : Set (Rect d m) := {J | ∀ i j, J i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hc : IsCompact S :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hclosed : IsClosed {J : Rect d m | Jᴴ * J = 1} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  apply hc.of_isClosed_subset hclosed
  intro J hJ i j
  have hh := congrArg (fun Z : Square m => (Z j j).re) hJ
  have hs : (∑ a : Fin d, ‖J a j‖ ^ 2) = 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Matrix.one_apply,
      ite_true, Complex.one_re] at hh
    have h (a : Fin d) : (star (J a j) * J a j).re = ‖J a j‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa only [h] using hh
  have hle : ‖J i j‖ ^ 2 ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun a _ => sq_nonneg ‖J a j‖) (Finset.mem_univ i)
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith only [norm_nonneg (J i j), hle]

private theorem exists_support_of_rank_eq {d r : ℕ} (X : Square d) (hX : X.PosSemidef)
    (hXne : X ≠ 0) (hr : X.rank = r) :
    ∃ J : Rect d r, Jᴴ * J = 1 ∧ J * (Jᴴ * X * J) * Jᴴ = X := by
  subst r
  obtain ⟨S⟩ := exists_faithfulSupport X hX hXne
  exact ⟨S.embedding, S.isometry, S.reconstruct⟩

/-- Returning states of maximal rank admit a subsequence with support frames
converging to a support frame of the original state. -/
theorem exists_convergentSupportFrames_rank {d : ℕ} {X : Square d}
    (S : FaithfulSupport X) (u : ℕ → Square d) (hu : Tendsto u atTop (𝓝 X))
    (hU : ∀ n, (u n).PosSemidef) (hne : ∀ n, u n ≠ 0) (hmax : ∀ n, (u n).rank ≤ X.rank) :
    ∃ (m : ℕ → ℕ) (J : ℕ → Rect d X.rank) (K : Rect d X.rank),
      StrictMono m ∧ Tendsto J atTop (𝓝 K) ∧ Kᴴ * K = 1 ∧
      K * (Kᴴ * X * K) * Kᴴ = X ∧
      ∀ n, (u (m n)).rank = X.rank ∧ (J n)ᴴ * J n = 1 ∧
        J n * ((J n)ᴴ * u (m n) * J n) * (J n)ᴴ = u (m n) := by
  let _ : FirstCountableTopology (Rect d X.rank) := by
    change FirstCountableTopology (Fin d → Fin X.rank → ℂ)
    infer_instance
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.rank_eventually_eq u hu hmax)
  have h (n : ℕ) : ∃ J : Rect d X.rank, Jᴴ * J = 1 ∧
      J * (Jᴴ * u (n+N) * J) * Jᴴ = u (n+N) :=
    exists_support_of_rank_eq _ (hU _) (hne _) (hN _ (Nat.le_add_left _ _))
  choose J hJ using h
  obtain ⟨K, hK, m, hm, hlim⟩ :=
    (isCompact_rectangularIsometries d X.rank).tendsto_subseq (fun n => (hJ n).1)
  let t := fun n => m n + N
  have hmono : StrictMono t := fun i j hij => Nat.add_lt_add_right (hm hij) N
  refine ⟨t, J ∘ m, K, hmono, hlim, hK, ?_,
    fun n => ⟨hN _ (Nat.le_add_left _ _), hJ (m n)⟩⟩
  have hu' : Tendsto (u ∘ t) atTop (𝓝 X) := hu.comp hmono.tendsto_atTop
  let F (Z : Rect d X.rank × Square d) := Z.1 * (Z.1ᴴ * Z.2 * Z.1) * Z.1ᴴ
  have hF : Continuous F := by unfold F; fun_prop
  have hlim' := (hF.tendsto (K, X)).comp (hlim.prodMk_nhds hu')
  have hEq : F ∘ (fun n => ((J ∘ m) n, (u ∘ t) n)) = u ∘ t := by
    funext n
    exact (hJ (m n)).2
  rw [hEq] at hlim'
  exact tendsto_nhds_unique hlim' hu'

theorem exists_convergentSupportFrames {d : ℕ} {X : Square d}
    (S : FaithfulSupport X) (u : ℕ → Square d) (hu : Tendsto u atTop (𝓝 X))
    (hU : ∀ n, (u n).PosSemidef) (hne : ∀ n, u n ≠ 0) (hmax : ∀ n, (u n).rank ≤ X.rank) :
    ∃ (m : ℕ → ℕ) (J : ℕ → Rect d X.rank) (K : Rect d X.rank),
      StrictMono m ∧ Tendsto J atTop (𝓝 K) ∧ Kᴴ * K = 1 ∧
      K * (Kᴴ * X * K) * Kᴴ = X ∧
      ∀ n, (J n)ᴴ * J n = 1 ∧ J n * ((J n)ᴴ * u (m n) * J n) * (J n)ᴴ = u (m n) := by
  obtain ⟨m, J, K, hm, hJ, hK, hX, h⟩ := exists_convergentSupportFrames_rank S u hu hU hne hmax
  exact ⟨m, J, K, hm, hJ, hK, hX, fun n => (h n).2⟩

theorem compression_posDef_of_reconstruct {d : ℕ} {X : Square d} (hX : X.PosSemidef)
    (J : Rect d X.rank) (hJ : J * (Jᴴ * X * J) * Jᴴ = X) :
    (Jᴴ * X * J).PosDef := by
  classical
  let B := Jᴴ * X * J
  have hB : B.PosSemidef := hX.conjTranspose_mul_mul_same J
  have h₁ : X.rank ≤ B.rank := by
    calc
      X.rank = (J * B * Jᴴ).rank := (congrArg Matrix.rank hJ).symm
      _ ≤ _ := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h₂ : B.rank ≤ X.rank := by simpa only [Fintype.card_fin] using B.rank_le_card_width
  have hr : B.rank = X.rank := le_antisymm h₂ h₁
  have he := hB.isHermitian.rank_eq_card_non_zero_eigs
  rw [hr] at he
  let f : {i : Fin X.rank // hB.isHermitian.eigenvalues i ≠ 0} → Fin X.rank := Subtype.val
  have hcard : Fintype.card {i : Fin X.rank // hB.isHermitian.eigenvalues i ≠ 0} =
      Fintype.card (Fin X.rank) := he.symm.trans (Fintype.card_fin _).symm
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨Subtype.val_injective, hcard⟩).2
  apply hB.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  obtain ⟨j, rfl⟩ := hsurj i
  exact lt_of_le_of_ne (hB.eigenvalues_nonneg _) j.property.symm

theorem posDef_spectral_gap {d : ℕ} (hd : 0 < d) {B : Square d}
    (hB : B.PosDef) : ∃ μ : ℝ,
      0 < μ ∧ IsLeast (Set.range hB.isHermitian.eigenvalues) μ ∧
      (B - (μ : ℂ) • (1 : Square d)).PosSemidef := by
  classical
  let H := hB.isHermitian
  let U := H.eigenvectorUnitary
  let eig := H.eigenvalues
  let F := Finset.univ.image eig
  have hn : F.Nonempty := ⟨eig ⟨0,hd⟩, Finset.mem_image.mpr ⟨⟨0,hd⟩, Finset.mem_univ _, rfl⟩⟩
  let μ := F.min' hn
  have hl (i : Fin d) : μ ≤ eig i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hpos : 0 < μ := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (F.min'_mem hn)
    change 0 < F.min' hn
    rw [← hi]
    exact H.posDef_iff_eigenvalues_pos.mp hB i
  refine ⟨μ, hpos, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (F.min'_mem hn)
    exact ⟨i, hi⟩
  · rintro _ ⟨i, rfl⟩
    exact hl i
  have hs : AlbertSequential.unitaryRealDiagonal U eig = B := by
    rw [AlbertSequential.unitaryRealDiagonal, Unitary.conjStarAlgAut_apply]
    change (U : Square d) * Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) * star (U : Square d) = B
    exact H.spectral_theorem.symm
  have hm : AlbertSequential.unitaryRealDiagonal U (fun _ => μ) = (μ : ℂ) • (1 : Square d) := by
    unfold AlbertSequential.unitaryRealDiagonal
    have hI : Matrix.diagonal (fun _ : Fin d => (μ : ℂ)) = (μ : ℂ) • (1 : Square d) := by
      ext i j
      rw [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp
    change (Unitary.conjStarAlgAut ℂ (Square d) U) (Matrix.diagonal (fun _ : Fin d => (μ : ℂ))) = _
    rw [hI, map_smul, map_one]
  rw [← hs, ← hm, AlbertSequential.unitaryRealDiagonal_sub]
  exact AlbertSequential.unitaryRealDiagonal_positive _ _ (fun i => sub_nonneg.mpr (hl i))

theorem posDef_exists_subtract_positive_scalar {d : ℕ} (hd : 0 < d) {B : Square d}
    (hB : B.PosDef) : ∃ μ : ℝ, 0 < μ ∧ (B - (μ : ℂ) • (1 : Square d)).PosSemidef := by
  obtain ⟨μ, hμ, _, h⟩ := posDef_spectral_gap hd hB
  exact ⟨μ, hμ, h⟩

end FiniteMemory.Chains
