module

public import FiniteMemory.Core.StaticLower
public import FiniteMemory.Core.Pairing
public import FiniteMemory.Lift.WholeCone
public import FiniteMemoryTargets.Definitions
public import DiagPeirceAnchor
public import FrameSlotNormalizers

/-!
Definitions for the least sizes of psd lifts of the Albert cone, the cone of squares of the
compact Albert algebra (Sections 6.2 and 6.3 and Proposition 7.1 of the paper), and the named
intermediate statements of the proof of Theorem 6.9.

Section 1 defines complex, real and quaternionic psd lifts of the cone `Ω`. Section 2 defines the
Hankel blocks and normalized prefix states of the nine-letter process. Sections 3 to 5 define the
atom chart at `E₁₁`, the data produced by steps 1 to 3 of the proof of Theorem 6.9, and a model of
the half-spin representation of `Spin(10, ℂ)`. Section 6 states Lemmas 6.7 and 6.8, Theorem 6.9
and Proposition 7.1 as propositions. Section 7 combines the step statements.

The step statements (`FactorsStatement`, `RegularPointStatement`, `HessianStatement`,
`RankOneBound`, `RowsBound`, `SpinorFacts` and their real versions) are intermediate results of
the proof. Each is proved in the module named in its docstring, and `FiniteMemory.Twelve.Main`
assembles the final theorems.
-/

@[expose] public section

noncomputable section

namespace FiniteMemory.Twelve

open AlbertSequential
open scoped Matrix ComplexOrder

/-- The compact octonions are a real vector space of dimension eight. -/
instance instFiniteDimensionalOctonion : FiniteDimensional ℝ Octonion :=
  inferInstanceAs (FiniteDimensional ℝ (Quaternion ℝ × Quaternion ℝ))

/-- The compact Albert algebra is a finite-dimensional real vector space. -/
instance instFiniteDimensionalAlbert : FiniteDimensional ℝ Albert :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin 3 → ℝ) × (Fin 3 → Octonion)))

/-! ## 1. Cones and lifts (Section 6.2 and Proposition 7.1) -/

/-- The Albert cone `Ω`, the cone of squares. -/
abbrev AlbertCone : Set Albert := {x | IsPositive x}

/-- A complex psd lift of `Ω` of size `k`: a real subspace `S ⊆ Herm_k(ℂ)` and a real-linear
`χ : S → Alb` with `χ(S ∩ psd) = Ω` (the structure `ProjectedHermitianLift`). -/
abbrev ComplexPsdLift (k : ℕ) := ProjectedHermitianLift AlbertCone k

/-- A real psd lift of size `k`: `Herm_k(ℝ)` (real symmetric matrices) in place of `Herm_k(ℂ)`. -/
structure RealPsdLift (k : ℕ) where
  slice : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)
  symmetric : ∀ X ∈ slice, X.IsSymm
  projection : slice →ₗ[ℝ] Albert
  image_psd : projection '' {X : slice | (X : Matrix (Fin k) (Fin k) ℝ).PosSemidef} = AlbertCone

/-- Positive semidefinite quaternionic Hermitian matrix: `X* = X` and `Re(v* X v) ≥ 0`. -/
def QuatPosSemidef {k : ℕ} (X : Matrix (Fin k) (Fin k) (Quaternion ℝ)) : Prop :=
  Xᴴ = X ∧ ∀ v : Fin k → Quaternion ℝ, 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re

/-- A quaternionic psd lift of size `k`: `Herm_k(ℍ)` in place of `Herm_k(ℂ)`. -/
structure QuatPsdLift (k : ℕ) where
  slice : Submodule ℝ (Matrix (Fin k) (Fin k) (Quaternion ℝ))
  hermitian : ∀ X ∈ slice, Xᴴ = X
  projection : slice →ₗ[ℝ] Albert
  image_psd : projection '' {X : slice | QuatPosSemidef (X : Matrix (Fin k) (Fin k) (Quaternion ℝ))} =
    AlbertCone

/-! ## 2. Hankel blocks and normalized prefix states of the nine-letter process (Section 6.2 and
Lemma 6.8) -/

open FiniteMemoryTargets in
/-- The Hankel block `(rec(uv))_{u ∈ Al^s, v ∈ Al^t}` of Theorem 6.9(2). Here `rec` is the
nine-letter process (`r` in the paper) and `Al` the set of its nine letters; `u` is the prefix (the
past word) and `v` the suffix (the future word). -/
def cutTable (s t : ℕ) : (Fin s → Letter) → (Fin t → Letter) → ℝ :=
  fun u v => record (List.ofFn u ++ List.ofFn v)

open FiniteMemoryTargets in
/-- The normalized state `W_u(e/3) / rec(u)` after reading `u` (letters applied left to right). -/
def prefixState (w : List Letter) : FiniteMemoryTargets.Albert :=
  (record w)⁻¹ • w.foldl step ((1 / 3 : ℝ) • unit)

open FiniteMemoryTargets in
/-- The states of `Alb`: squares of trace one. -/
def densities : Set FiniteMemoryTargets.Albert :=
  {ρ | (∃ y, ρ = jordan y y) ∧ tr ρ = 1}

/-! ## 3. Octonionic lines (Lemma 6.7) and the atom chart at `E₁₁` -/

/-- `𝓛_m = {(x, xm)}` for the compact Cayley–Dickson product of the pinned Albert algebra. -/
def lineSlope (m : Octonion) : Set (Octonion × Octonion) := {z | z.2 = octonionMul z.1 m}

/-- `𝓛_∞ = 0 ⊕ 𝕆`. -/
def lineInfinity : Set (Octonion × Octonion) := {z | z.1 = 0}

/-- Chart parameters `(x, y) ∈ 𝕆² = ℝ¹⁶`, written through the underlying quaternion pairs so
that a norm is available (`Octonion` itself carries no norm instance). -/
abbrev ChartSpace := (Quaternion ℝ × Quaternion ℝ) × (Quaternion ℝ × Quaternion ℝ)

/-- The identification of a quaternion pair with an octonion (definitional). -/
def toOct (q : Quaternion ℝ × Quaternion ℝ) : Octonion := q

def toOctPair (z : ChartSpace) : Octonion × Octonion := (toOct z.1, toOct z.2)

/-- Atoms near `E₁₁`: `p' = vv*/|v|²` with `v = (1, x, y)` (step 2). -/
def atomChart (z : ChartSpace) : Albert :=
  (1 + octNormSq (toOct z.1) + octNormSq (toOct z.2))⁻¹ •
    octDyad ![octonionScalar 1, toOct z.1, toOct z.2]

/-- Atoms orthogonal to `E₁₁`: `q = ww*/|w|²` with `w = (0, u, b)`, `b` real. -/
def orthAtom (u : Octonion) (b : ℝ) : Albert :=
  (octNormSq u + b ^ 2)⁻¹ • octDyad ![0, u, octonionScalar b]

/-- `T_q(x, y) = x̄u + bȳ` (equation (6.7)). -/
def Tq (u : Octonion) (b : ℝ) (z : Octonion × Octonion) : Octonion :=
  octonionMul (octonionConj z.1) u + b • octonionConj z.2

/-! ## 4. Intermediate statements for Theorem 6.9(1)

Each step statement below is a named intermediate result of the proof of Theorem 6.9. The final
theorems in `FiniteMemory.Twelve.Main` are stated directly; these propositions only organize
their proofs. -/

/-- Step 1: a lift together with psd dual factors `B_q` for every atom `q`. -/
structure FactoredLift (k : ℕ) extends ComplexPsdLift k where
  dual : Albert → Matrix (Fin k) (Fin k) ℂ
  dual_psd : ∀ q, IsAtom q → (dual q).PosSemidef
  dual_pairing : ∀ q, IsAtom q → ∀ X : slice,
    ((dual q * (X : Matrix (Fin k) (Fin k) ℂ)).trace).re = tracePairing q (projection X)

/-- Real lifts seen as complex ones: slice and dual factors real. -/
def FactoredLift.IsReal {k : ℕ} (F : FactoredLift k) : Prop :=
  (∀ X ∈ F.slice, ∀ i j, (X i j).im = 0) ∧ ∀ q, IsAtom q → ∀ i j, (F.dual q i j).im = 0

/-- `[1;Z] C [1;Z]* = [[C, C Z*], [Z C, Z C Z*]]` on `P ⊕ N`. -/
def graphMatrix {j m : ℕ} (Z : Matrix (Fin m) (Fin j) ℂ) (C : Matrix (Fin j) (Fin j) ℂ) :
    Matrix (Fin j ⊕ Fin m) (Fin j ⊕ Fin m) ℂ :=
  Matrix.fromBlocks C (C * Zᴴ) (Z * C) (Z * C * Zᴴ)

/-- Step 2: after composing `χ` with an automorphism, a section over the atom chart
near `E₁₁` of constant rank `j`, in graph form, with `Z` differentiable at `0`. -/
structure RegularPoint {k : ℕ} (F : FactoredLift k) where
  j : ℕ
  m : ℕ
  e : Fin k ≃ Fin j ⊕ Fin m
  one_le_j : 1 ≤ j
  U : Matrix (Fin k) (Fin k) ℂ
  U_unitary : U ∈ Matrix.unitaryGroup (Fin k) ℂ
  Z : ChartSpace → Matrix (Fin m) (Fin j) ℂ
  C : ChartSpace → Matrix (Fin j) (Fin j) ℂ
  D : ChartSpace →L[ℝ] Matrix (Fin m) (Fin j) ℂ
  Z_zero : Z 0 = 0
  Z_deriv : HasFDerivAt Z D 0
  C_cont : ContinuousAt C 0
  C_posDef : (C 0).PosDef
  section_mem : ∀ᶠ z in nhds (0 : ChartSpace), ∃ X : F.slice,
    (X : Matrix (Fin k) (Fin k) ℂ) = U * (graphMatrix (Z z) (C z)).submatrix e e * Uᴴ ∧
      F.projection X = atomChart z

/-- The real version: `U`, `Z`, `C` real (a real slice admits such a section). -/
def RegularPoint.IsReal {k : ℕ} {F : FactoredLift k} (R : RegularPoint F) : Prop :=
  (∀ i j, (R.U i j).im = 0) ∧ (∀ z i j, (R.Z z i j).im = 0) ∧ ∀ z i j, (R.C z i j).im = 0

/-- The data that steps 4–8 use, and nothing else: a real-linear
`D : ℝ¹⁶ → Hom(ℂ^j, ℂ^m)` (the paper's `D = dZ · C(p)^{1/2}`) and psd `β_q` on `N = ℂ^m`
satisfying equation (6.7) for every atom `q ⊥ E₁₁`. -/
structure HessianData where
  j : ℕ
  m : ℕ
  one_le_j : 1 ≤ j
  D : ChartSpace →ₗ[ℝ] Matrix (Fin m) (Fin j) ℂ
  β : Octonion → ℝ → Matrix (Fin m) (Fin m) ℂ
  β_psd : ∀ u b, (β u b).PosSemidef
  identity : ∀ (u : Octonion) (b : ℝ), (u ≠ 0 ∨ b ≠ 0) → ∀ w : ChartSpace,
    ((β u b * D w * (D w)ᴴ).trace).re =
      octNormSq (Tq u b (toOctPair w)) / (octNormSq u + b ^ 2)

def HessianData.IsReal (H : HessianData) : Prop :=
  (∀ w i j, (H.D w i j).im = 0) ∧ ∀ u b i j, (H.β u b i j).im = 0

/-- Step 1 (factors), proved as `factorsStatement` in `FiniteMemory.Twelve.DualFactors`. -/
def FactorsStatement : Prop :=
  ∀ k, Nonempty (ComplexPsdLift k) → ∃ k' ≤ k, Nonempty (FactoredLift k')

/-- Step 2 (a regular point), proved as `regularPointStatement` in
`FiniteMemory.Twelve.RegularPoint`. -/
def RegularPointStatement : Prop :=
  ∀ k (_F : FactoredLift k), ∃ F' : FactoredLift k, Nonempty (RegularPoint F')

/-- Step 3 (Hessian), proved as `hessianStatement` in `FiniteMemory.Twelve.Hessian`. -/
def HessianStatement : Prop :=
  ∀ k (F : FactoredLift k) (R : RegularPoint F), ∃ H : HessianData, H.j = R.j ∧ H.j + H.m = k

/-- Step 4 (rank one), proved with Lemma 6.7 as `rankOneBound` in `FiniteMemory.Twelve.RankOne`. -/
def RankOneBound : Prop := ∀ H : HessianData, H.j = 1 → 12 ≤ H.j + H.m

/-- Steps 5 to 8 (spinors, rows, codimension two, cases), proved as `rowsBound` in
`FiniteMemory.Twelve.Rows`. -/
def RowsBound : Prop := ∀ H : HessianData, 2 ≤ H.j → 12 ≤ H.j + H.m

/-! Real versions of the step statements, for Proposition 7.1. They are proved beside their
complex versions. -/

def RealFactorsStatement : Prop :=
  ∀ k, Nonempty (RealPsdLift k) → ∃ k' ≤ k, ∃ F : FactoredLift k', F.IsReal

def RealRegularPointStatement : Prop :=
  ∀ k (F : FactoredLift k), F.IsReal →
    ∃ F' : FactoredLift k, F'.IsReal ∧ ∃ R : RegularPoint F', R.IsReal

def RealHessianStatement : Prop :=
  ∀ k (F : FactoredLift k) (R : RegularPoint F), F.IsReal → R.IsReal →
    ∃ H : HessianData, H.IsReal ∧ H.j = R.j ∧ H.j + H.m = k

def RealRankOneBound : Prop := ∀ H : HessianData, H.IsReal → H.j = 1 → 17 ≤ H.j + H.m

def RealRowsBound : Prop := ∀ H : HessianData, H.IsReal → 2 ≤ H.j → 14 ≤ H.j + H.m

/-! ## 5. The half-spin model of step 5 -/

abbrev SpinVec := Fin 10 → ℂ
abbrev Spinor := Fin 16 → ℂ

/-- `(n, n) = n₀² − n₁² − ⋯ − n₉²` and its polarization. -/
def qform (n : SpinVec) : ℂ := n 0 ^ 2 - ∑ i : Fin 9, n i.succ ^ 2
def polar (a b : SpinVec) : ℂ := a 0 * b 0 - ∑ i : Fin 9, a i.succ * b i.succ

/-- A Clifford module structure for `ℂ¹⁰` on `Δ ⊕ Δ'` (both `ℂ¹⁶`): `n · s` maps `Δ → Δ'`. -/
structure HalfSpinModel where
  act : SpinVec →ₗ[ℂ] Spinor →ₗ[ℂ] Spinor
  actDual : SpinVec →ₗ[ℂ] Spinor →ₗ[ℂ] Spinor
  clifford : ∀ n s, actDual n (act n s) = qform n • s
  clifford' : ∀ n s, act n (actDual n s) = qform n • s

namespace HalfSpinModel

variable (M : HalfSpinModel)

def ann (s : Spinor) : Submodule ℂ SpinVec := LinearMap.ker (M.act.flip s)

def IsPure (s : Spinor) : Prop := s ≠ 0 ∧ Module.finrank ℂ (M.ann s) = 5

/-- Fact (i): a nonzero spinor that is not pure has a one-dimensional annihilator. -/
def FactI : Prop := ∀ s, s ≠ 0 → ¬ M.IsPure s → Module.finrank ℂ (M.ann s) = 1

/-- Fact (ii): a quadratic `θ : Δ → ℂ¹⁰` with `θ(s) · s = 0`, vanishing exactly on pure
spinors and `0`. -/
def FactII : Prop :=
  ∃ Bθ : Spinor →ₗ[ℂ] Spinor →ₗ[ℂ] SpinVec,
    (∀ s, M.act (Bθ s s) s = 0) ∧ ∀ s, Bθ s s = 0 ↔ (s = 0 ∨ M.IsPure s)

/-- Fact (iii): a linear space of pure spinors and `0` has dimension at most `5`. -/
def FactIII : Prop :=
  ∀ H : Submodule ℂ Spinor, (∀ s ∈ H, s ≠ 0 → M.IsPure s) → Module.finrank ℂ H ≤ 5

/-- Fact (iv), in the form used: the common kernel in `Δ` of a totally isotropic subspace of
dimension `m ≤ 4` has dimension at most `2^(4-m)`. -/
def FactIV : Prop :=
  ∀ A : Submodule ℂ SpinVec, (∀ a ∈ A, ∀ b ∈ A, polar a b = 0) →
    Module.finrank ℂ A ≤ 4 →
      Module.finrank ℂ (⨅ a : A, LinearMap.ker (M.act (a : SpinVec)) : Submodule ℂ Spinor) ≤
        2 ^ (4 - Module.finrank ℂ A)

end HalfSpinModel

/-- Octonion coordinates in the order `1, i, j, k, ℓ, iℓ, jℓ, kℓ`. -/
def octCoord (x : Octonion) : Fin 8 → ℝ :=
  ![(x : Quaternion ℝ × Quaternion ℝ).1.re, (x : Quaternion ℝ × Quaternion ℝ).1.imI,
    (x : Quaternion ℝ × Quaternion ℝ).1.imJ, (x : Quaternion ℝ × Quaternion ℝ).1.imK,
    (x : Quaternion ℝ × Quaternion ℝ).2.re, (x : Quaternion ℝ × Quaternion ℝ).2.imI,
    (x : Quaternion ℝ × Quaternion ℝ).2.imJ, (x : Quaternion ℝ × Quaternion ℝ).2.imK]

def pairCoord (z : Octonion × Octonion) : Fin 16 → ℝ := Fin.append (octCoord z.1) (octCoord z.2)

/-- `γ(t, m) = [[t, l_m], [l_{m̄}, −t]]` on `𝕆²` (step 3). -/
def realGamma (t : ℝ) (m : Octonion) (z : Octonion × Octonion) : Octonion × Octonion :=
  (t • z.1 + octonionMul m z.2, octonionMul (octonionConj m) z.1 - t • z.2)

/-- The real vector `(1, t, m) ∈ ℂ¹⁰`. -/
def realVec (t : ℝ) (m : Octonion) : SpinVec :=
  Fin.cons 1 (Fin.cons (t : ℂ) (fun i => (octCoord m i : ℂ)))

/-- The model is the paper's: `n · s = (n₀ + γ(𝐧)) s` for real `n = (1, t, m)` on real `s`,
which by linearity determines `act` completely. -/
def HalfSpinModel.MatchesGamma (M : HalfSpinModel) : Prop :=
  ∀ (t : ℝ) (m : Octonion) (z : Octonion × Octonion),
    M.act (realVec t m) (fun i => (pairCoord z i : ℂ)) =
      fun i => ((pairCoord z i + pairCoord (realGamma t m z) i : ℝ) : ℂ)

/-- The four facts of step 5 for the model of the paper, proved as `Spinor.spinorFacts` in
`FiniteMemory.Twelve.Spinor`. -/
def SpinorFacts : Prop :=
  ∃ M : HalfSpinModel, M.MatchesGamma ∧ M.FactI ∧ M.FactII ∧ M.FactIII ∧ M.FactIV

/-! ## 6. The four statements, as propositions -/

/-- Lemma 6.7. -/
def SpreadStatement : Prop :=
  ∀ (W : Submodule ℝ (Octonion × Octonion)) (I : W →ₗ[ℝ] W),
    (∀ w, I (I w) = -w) →
    (∀ w : W, (w : Octonion × Octonion) ∈ lineInfinity →
      (I w : Octonion × Octonion) ∈ lineInfinity) →
    (∀ (m : Octonion) (w : W), (w : Octonion × Octonion) ∈ lineSlope m →
      (I w : Octonion × Octonion) ∈ lineSlope m) →
    Module.finrank ℝ W ≤ 10

/-- Lemma 6.8: the normalized prefix states are states and are dense in the state space. -/
def WordDensityStatement : Prop :=
  Set.range prefixState ⊆ densities ∧ densities ⊆ closure (Set.range prefixState)

/-- The lower half of Theorem 6.9(1). -/
def LowerBoundStatement : Prop := ∀ k, Nonempty (ComplexPsdLift k) → 12 ≤ k

/-- Theorem 6.9(1). -/
def TwelveLiftStatement : Prop := IsLeast {k | Nonempty (ComplexPsdLift k)} 12

/-- Theorem 6.9(2): complex psd rank exactly `12` for all `s, t ≥ n₀`. -/
def TwelveCutStatement : Prop :=
  ∃ n₀ : ℕ, ∀ s t, n₀ ≤ s → n₀ ≤ t →
    IsLeast {d | FiniteMemory.HasPSDFactorization (cutTable s t) d} 12

/-- Proposition 7.1. -/
def FieldLiftsStatement : Prop :=
  (∃ m, IsLeast {k | Nonempty (RealPsdLift k)} m ∧ 14 ≤ m ∧ m ≤ 17) ∧
    (∃ m, IsLeast {k | Nonempty (QuatPsdLift k)} m ∧ 7 ≤ m ∧ m ≤ 9)

/-! ## 7. Assembly of the step statements -/

theorem lowerBound_of_steps (h1 : FactorsStatement) (h2 : RegularPointStatement)
    (h3 : HessianStatement) (h4 : RankOneBound) (h5 : RowsBound) : LowerBoundStatement := by
  intro k hk
  obtain ⟨k', hk', ⟨F⟩⟩ := h1 k hk
  obtain ⟨F', ⟨R⟩⟩ := h2 k' F
  obtain ⟨H, hj, hsum⟩ := h3 k' F' R
  have hH : 12 ≤ H.j + H.m := by
    rcases Nat.lt_or_ge H.j 2 with h | h
    · exact h4 H (by have := H.one_le_j; omega)
    · exact h5 H h
  omega

theorem twelveLift_of_lowerBound (h : LowerBoundStatement) : TwelveLiftStatement :=
  ⟨⟨FiniteMemory.Lift.albertProjectedLiftTwelve⟩, fun _ hk => h _ hk⟩

theorem realLowerBound_of_steps (h1 : RealFactorsStatement) (h2 : RealRegularPointStatement)
    (h3 : RealHessianStatement) (h4 : RealRankOneBound) (h5 : RealRowsBound) :
    ∀ k, Nonempty (RealPsdLift k) → 14 ≤ k := by
  intro k hk
  obtain ⟨k', hk', F, hF⟩ := h1 k hk
  obtain ⟨F', hF', R, hR⟩ := h2 k' F hF
  obtain ⟨H, hHr, hj, hsum⟩ := h3 k' F' R hF' hR
  have hH : 14 ≤ H.j + H.m := by
    rcases Nat.lt_or_ge H.j 2 with h | h
    · have := h4 H hHr (by have := H.one_le_j; omega); omega
    · exact h5 H hHr h
  omega

/-- From an upper witness and a lower bound, the least size exists and lies in the range. -/
theorem exists_isLeast_of_bounds {P : ℕ → Prop} {a b : ℕ} (hb : P b) (ha : ∀ k, P k → a ≤ k) :
    ∃ m, IsLeast {k | P k} m ∧ a ≤ m ∧ m ≤ b := by
  classical
  have hex : ∃ k, P k := ⟨b, hb⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩,
    ha _ (Nat.find_spec hex), Nat.find_min' hex hb⟩

theorem fieldLifts_of_bounds (r17 : Nonempty (RealPsdLift 17))
    (r14 : ∀ k, Nonempty (RealPsdLift k) → 14 ≤ k)
    (h9 : Nonempty (QuatPsdLift 9)) (h7 : ∀ k, Nonempty (QuatPsdLift k) → 7 ≤ k) :
    FieldLiftsStatement :=
  ⟨exists_isLeast_of_bounds r17 r14, exists_isLeast_of_bounds h9 h7⟩

end FiniteMemory.Twelve
