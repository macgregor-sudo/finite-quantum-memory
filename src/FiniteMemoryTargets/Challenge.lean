module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Quaternion

/-! Statements on CP realizations of functions on words and on psd lifts of the Albert cone (the
cone of squares of the compact Albert algebra). The nine-letter process uses the compact
Cayley–Dickson convention of `albert-sequential-measurements` v2.0.0 (its `src/Defs.lean`). -/
@[expose] public section
noncomputable section
namespace FiniteMemoryTargets
open Matrix
open scoped BigOperators ComplexOrder

/-- An octonion as a pair of real quaternions, and a Hermitian array with three upper off-diagonal
entries. -/
abbrev Oct := Quaternion ℝ × Quaternion ℝ
abbrev Albert := (Fin 3 → ℝ) × (Fin 3 → Oct)
abbrev Letter := Fin 3 × Fin 3

/-- The compact octonion product and conjugate. -/
def omul (x y : Oct) : Oct := (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)
def oconj (x : Oct) : Oct := (star x.1, -x.2)
def scalar (r : ℝ) : Oct := (⟨r,0,0,0⟩,0)

/-- Reconstruct the Hermitian matrix, upper off-diagonal entries in the order 12, 13, 23. -/
def entries (x : Albert) : Fin 3 → Fin 3 → Oct :=
  ![![scalar (x.1 0), x.2 0, x.2 1], ![oconj (x.2 0), scalar (x.1 1), x.2 2],
    ![oconj (x.2 1), oconj (x.2 2), scalar (x.1 2)]]
/-- The symmetrized binary matrix product in Hermitian coordinates. -/
def jordan (x y : Albert) : Albert :=
  let mul (a b : Albert) (i j : Fin 3) := ∑ k, omul (entries a i k) (entries b k j)
  let z (i j : Fin 3) := mul x y i j + mul y x i j
  (1 / 2 : ℝ) • (fun i => (z i i).1.re, ![z 0 1, z 0 2, z 1 2])
def unit : Albert := (fun _ => 1, fun _ => 0)
def tr (x : Albert) : ℝ := ∑ i, x.1 i

/-- The spectral projections for eigenvalues zero, s and −s, used only at s=5 or s=3. -/
def spectral (z : Albert) (s : ℝ) : Fin 3 → Albert :=
  ![unit - (s*s)⁻¹ • jordan z z, (2*s*s)⁻¹ • (jordan z z + s • z),
    (2*s*s)⁻¹ • (jordan z z - s • z)]
/-- `frameX` is the matrix whose spectral idempotents form the second of three ordered frames,
`frameY` the third. A letter records the setting and the outcome. -/
def frameX : Albert := (0, ![scalar 3, 0, scalar 4])
def frameY : Albert := (0, ![(⟨0,2,0,0⟩,0), (0,1), (⟨0,0,2,0⟩,0)])
def atom (a : Letter) : Albert :=
  ![fun i => (fun j => if j = i then 1 else 0, 0), spectral frameX 5, spectral frameY 3] a.1 a.2
/-- At sharpness one half the uniform setting-and-outcome update is U_(e+c_a)/18, with c_a the atom
of the letter a. -/
def step (x : Albert) (a : Letter) : Albert :=
  let z := unit + atom a
  (1/18 : ℝ) • (2 • jordan z (jordan z x) - jordan (jordan z z) x)
/-- Trace after reading the letters from left to right, starting from the maximally mixed state
e/3. -/
def record (w : List Letter) : ℝ := tr (w.foldl step ((1/3 : ℝ) • unit))

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
abbrev Mat (d : ℕ) := Rect d d
abbrev Word (A : Type*) (L : ℕ) := Fin L → A
/-- A completely positive map in finite dimensions, given by its rectangular Kraus operators. -/
def applyK {m n : ℕ} (K : List (Rect m n)) (x : Mat n) : Mat m :=
  (K.map (fun k : Rect m n => k * x * k.conjTranspose)).sum
def deviceLaw {A : Type*} {d : ℕ} (K : A → List (Mat d)) (x : Mat d) (w : List A) : ℝ :=
  (w.foldl (fun y a => applyK (K a) y) x).trace.re
def realizes {A : Type*} (p : List A → ℝ) (d : ℕ) : Prop :=
  ∃ (x : Mat d) (K : A → List (Mat d)), x.PosSemidef ∧ x.trace = 1 ∧ deviceLaw K x = p

/-- Ordered site transfer, allowing different vector spaces at consecutive positions. -/
def atEnd {L : ℕ} {V : Fin (L+1) → Type*} (x : V 0)
    (f : (i : Fin L) → V i.castSucc → V i.succ) : V (Fin.last L) :=
  Fin.induction x f (Fin.last L)
abbrev Tensors {L : ℕ} (D : Fin (L+1) → ℕ) (b : Fin L → ℕ) (A : Type*) :=
  (i : Fin L) → A → Fin (b i) → Rect (D i.succ) (D i.castSucc)
def transfer {A : Type*} {L c : ℕ} {D : Fin (L+1) → ℕ} {b : Fin L → ℕ}
    (K : Tensors D b A) (w : Word A L) (u : ∀ i, Fin (b i)) (B : Rect (D 0) c) : Rect (D (Fin.last L)) c :=
  atEnd (V := fun i => Rect (D i) c) B (fun i x => K i (w i) (u i) * x)

/-- A function on words of length L that has a purification of bond dimension at most d. The
three alternatives are an LPS in CP form, an LPS in Kraus form, and a periodic LPS. -/
def fits {A : Type*} {L : ℕ} (d : ℕ) (q : Word A L → ℝ) : Prop :=
  ∃ D : Fin (L+1) → ℕ, (∀ i, 0 < D i ∧ D i ≤ d) ∧
  ((∃ (x : Mat (D 0)) (z : Mat (D (Fin.last L)))
      (K : (i : Fin L) → A → List (Rect (D i.succ) (D i.castSucc))),
      x.PosSemidef ∧ z.PosSemidef ∧ ∀ w, q w =
        (z * atEnd (V := fun i => Mat (D i)) x (fun i y => applyK (K i (w i)) y)).trace.re) ∨
   (∃ (b : Fin L → ℕ) (K : Tensors D b A) (l r : ℕ) (B : Rect (D 0) l) (C : Rect r (D (Fin.last L))),
      ∀ w, q w = ∑ i : Fin l × (∀ t, Fin (b t)) × Fin r, ‖(C * transfer K w i.2.1 B) i.2.2 i.1‖ ^ 2) ∨
   (∃ (h : D 0 = D (Fin.last L)) (b : Fin L → ℕ) (K : Tensors D b A),
      ∀ w, q w = ∑ u : (∀ i, Fin (b i)), ‖((transfer K w u 1).submatrix (Fin.cast h) id).trace‖ ^ 2))

abbrev Space (N : ℕ) := Fin N → ℝ
abbrev EndR (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
/-- Orthonormal coordinates on any finite-dimensional simple Euclidean Jordan algebra of rank ≥2.
The last field exhibits a nonzero proper idempotent. -/
structure JordanSpace (N : ℕ) where
  mul : Space N →ₗ[ℝ] Space N →ₗ[ℝ] Space N
  e : Space N
  comm : ∀ x y, mul x y = mul y x
  identity : ∀ x, mul e x = x
  jordanIdentity : ∀ x y, mul (mul x y) (mul x x) = mul x (mul y (mul x x))
  euclidean : ∀ x y z, mul x y ⬝ᵥ z = x ⬝ᵥ mul y z
  simple : ∀ I : Submodule ℝ (Space N), (∀ x ∈ I, ∀ y, mul x y ∈ I) → I = ⊥ ∨ I = ⊤
  rankTwo : ∃ p, p ≠ 0 ∧ p ≠ e ∧ mul p p = p
def squares {N} (J : JordanSpace N) := Set.range (fun x => J.mul x x)
def coneGroup {N} (J : JordanSpace N) : Set (EndR N) :=
  {g | g.det = 1 ∧ g ∈ connectedComponentIn
    {h : EndR N | IsUnit h ∧ (fun x => h *ᵥ x) '' squares J = squares J} 1}

structure Model (A : Type*) (N : ℕ) where
  letter : A → EndR N
  start : Space N
  readout : Space N
def wordMatrix {A N} (M : Model A N) (w : List A) : EndR N :=
  w.foldl (fun t a => M.letter a * t) 1
def closedWords {A N} (M : Model A N) : Set (EndR N) :=
  closure {T | ∃ (c : ℝ) (w : List A), 0 < c ∧ T = c • wordMatrix M w}
def unitWord {A N} (M : Model A N) (g : EndR N) : Prop :=
  g ∈ closedWords M ∧ ∃ h ∈ closedWords M, g*h = 1 ∧ h*g = 1
def models {A N} (M : Model A N) (p : List A → ℝ) (J : JordanSpace N) : Prop :=
  p [] = 1 ∧ (∀ w, 0 ≤ p w ∧ M.readout ⬝ᵥ (wordMatrix M w *ᵥ M.start) = p w) ∧
  Submodule.span ℝ (Set.range fun w => wordMatrix M w *ᵥ M.start) = ⊤ ∧
  Submodule.span ℝ (Set.range fun w => Matrix.vecMul M.readout (wordMatrix M w)) = ⊤ ∧
  ∀ f : MvPolynomial (Fin N × Fin N) ℝ, let ev (g : EndR N) := MvPolynomial.eval (fun i => g i.1 i.2) f
    (∀ g ∈ coneGroup J, unitWord M g → ev g = 0) → ∀ g ∈ coneGroup J, ev g = 0

def jordanRep {N d} (J : JordanSpace N) (φ : Space N →ₗ[ℝ] Mat d) : Prop :=
  Function.Injective φ ∧ φ J.e = 1 ∧ (∀ x, (φ x).IsHermitian) ∧
  ∀ x y, 2 • φ (J.mul x y) = φ x * φ y + φ y * φ x
def isAlbert {N} (J : JordanSpace N) : Prop :=
  ∃ f : Space N ≃ₗ[ℝ] Albert, f J.e = unit ∧ ∀ x y, f (J.mul x y) = jordan (f x) (f y)
def matrixType {N} (J : JordanSpace N) (K : Type*) [Ring K] [StarRing K] [Algebra ℝ K] (n : ℕ) : Prop :=
  ∃ f : Space N →ₗ[ℝ] Matrix (Fin n) (Fin n) K, Function.Injective f ∧ f J.e = 1 ∧
  Set.range f = {x | x.IsHermitian} ∧ ∀ x y, 2 • f (J.mul x y) = f x * f y + f y * f x
def spinType {N} (J : JordanSpace N) (m : ℕ) : Prop :=
  ∃ f : Space N ≃ₗ[ℝ] ℝ × Space m, f J.e = (1,0) ∧ ∀ x y, f (J.mul x y) =
    ((f x).1 * (f y).1 + (f x).2 ⬝ᵥ (f y).2, (f x).1 • (f y).2 + (f y).1 • (f x).2)
def stationaryDevice {A : Type*} [Fintype A] (p : List A → ℝ) (d : ℕ) : Prop :=
  ∃ (x : Mat d) (K : A → List (Mat d)), x.PosSemidef ∧ x.trace = 1 ∧ deviceLaw K x = p ∧
  (∀ Y, ∑ a, (applyK (K a) Y).trace = Y.trace) ∧ (∑ a, applyK (K a) x) = x

open scoped Matrix.Norms.L2Operator
abbrev Op (d : ℕ) := Mat d →L[ℂ] Mat d
def reached {A d} (K : A → List (Mat d)) (x : Mat d) (w : List A) :=
  w.foldl (fun y a => applyK (K a) y) x
def reach {A d} (K : A → List (Mat d)) (x : Mat d) := Submodule.span ℝ (Set.range (reached K x))
def compress {A d m} (K : A → List (Mat d)) (V : Rect d m) (a : A) : List (Mat m) :=
  (K a).map (fun k => V.conjTranspose * k * V)
/-- `U` is a completely positive idempotent in the fibre over the identity of the closure of the
rescaled pairs of word operators, of least complex rank in the whole fibre. -/
def leastCorner {A N m} (M : Model A N) (K : A → List (Mat m)) (U : Op m) : Prop :=
  let F := {T : Op m | (T, (1 : EndR N)) ∈ closure {z : Op m × EndR N | ∃ (c : ℝ) (w : List A),
    0 < c ∧ z.2 = c • wordMatrix M w ∧ ∀ x, z.1 x = (c : ℂ) • reached K x w}}
  U ∈ F ∧ U * U = U ∧ (∃ D : List (Mat m), ∀ x, U x = applyK D x) ∧
    ∀ T ∈ F, Module.finrank ℂ U.toLinearMap.range ≤ Module.finrank ℂ T.toLinearMap.range
def lieCone {N} (J : JordanSpace N) := {Z : EndR N | ∀ t : ℝ, NormedSpace.exp (t • Z) ∈ coneGroup J}
def leftMul {N} (J : JordanSpace N) (x : Space N) : EndR N := LinearMap.toMatrix' (J.mul x)
def classicalLaw {A : Type*} (p : List A → ℝ) : Prop :=
  ∃ (m : ℕ) (D : Model A m), (∀ i, 0 ≤ D.start i ∧ 0 ≤ D.readout i) ∧
    (∀ a i j, 0 ≤ D.letter a i j) ∧ ∀ w, D.readout ⬝ᵥ (wordMatrix D w *ᵥ D.start) = p w
/-- The coordinate map Θ is extended by the idempotent U. Its product uses the inverse
of U(1) on its support (the four Moore–Penrose conditions). -/
def blockAlgebra {m r : ℕ} (n : Fin r → ℕ) (U : Op m) (Θ : Mat m →ₗ[ℂ] (∀ k, Mat (n k))) : Prop :=
  let h := U 1
  Function.Surjective Θ ∧ Θ.ker = U.toLinearMap.ker ∧ Θ h = 1 ∧
  (∀ x, Θ (U x) = Θ x ∧ Θ x.conjTranspose = star (Θ x)) ∧
  ∃ b : Mat m, h*b*h = h ∧ b*h*b = b ∧ (h*b).IsHermitian ∧ (b*h).IsHermitian ∧
    ∀ x y, Θ (U x * b * U y) = Θ x * Θ y
/-- The space of a Jordan representation occurs inside one block. The last implication spells
out complex irreducibility under the real Lie action (equivalently its complexification). -/
def insideBlock {N n u} (J : JordanSpace N) (s : EndR N →ₗ[ℝ] Mat n)
    (t : EndR N →ₗ[ℝ] Mat u) (φ : Space N →ₗ[ℝ] Mat u) : Prop :=
  0 < u ∧ u ≤ n ∧ jordanRep J φ ∧
  (∀ x, (leftMul J x).trace = 0 → φ x = 2 • t (leftMul J x)) ∧
  (∀ Z ∈ lieCone J, ∀ x, φ (Z *ᵥ x) = t Z * φ x + φ x * (t Z).conjTranspose) ∧
  ∃ V : Rect n u, Function.Injective V.mulVec ∧ (∀ Z ∈ lieCone J, s Z * V = V * t Z) ∧
    ∀ W : Submodule ℂ (Fin u → ℂ), (∀ Z ∈ lieCone J, ∀ v ∈ W, t Z *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤
/-- Map every reachable matrix to its state in the quasi-realization, then read the block action
on that quotient. -/
def containsAmplitudes {A N m} (J : JordanSpace N) (M : Model A N) (K : A → List (Mat m))
    (x : Mat m) (U : Op m) : Prop :=
  let R := reach K x
  ∃ (q : R →ₗ[ℝ] Space N), (∀ w, ∃ y : R, (y : Mat m) = reached K x w ∧ q y = wordMatrix M w *ᵥ M.start) ∧
    (∀ y : R, ∃ z : R, (z : Mat m) = U y ∧ q z = q y) ∧
    ((q '' {y : R | (y : Mat m).PosSemidef} = squares J) ∨
     (q '' {y : R | (y : Mat m).PosSemidef} = (fun z => -z) '' squares J)) ∧
    ∃ (r : ℕ) (n : Fin r → ℕ) (Θ : Mat m →ₗ[ℂ] (∀ k, Mat (n k))) (s : ∀ k, EndR N →ₗ[ℝ] Mat (n k)),
      (∀ k, 0 < n k) ∧ (∑ k, n k) ≤ m ∧ blockAlgebra n U Θ ∧
      (∀ k Z, Z ∈ lieCone J → ∀ Y ∈ lieCone J, s k (Z*Y-Y*Z) = s k Z * s k Y - s k Y * s k Z) ∧
      (∀ Z ∈ lieCone J, ∀ y : R, ∃ z : R, q z = Z *ᵥ q y ∧
        ∀ k, Θ z k = s k Z * Θ y k + Θ y k * (s k Z).conjTranspose) ∧
      ∃ (k : Fin r) (u : ℕ) (t : EndR N →ₗ[ℝ] Mat u) (φ : Space N →ₗ[ℝ] Mat u), insideBlock J (s k) t φ

def recordModel : Prop := ∃ (J : JordanSpace 27) (M : Model Letter 27), isAlbert J ∧
    models M record J ∧ ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup J, M.letter a = c • g
def recordProbabilities : Prop := record [] = 1 ∧ ∀ w,
    0 ≤ record w ∧ (∃ q : ℚ, (q : ℝ) = record w) ∧
    (∑ a, record (w ++ [a])) = record w ∧ (∑ a, record (a :: w)) = record w
def cutFactors (s t : ℕ) : Prop :=
    ∃ Q : (Fin s → Letter) → Matrix (Fin 12) (Fin 12) ℂ,
    ∃ R : (Fin t → Letter) → Matrix (Fin 12) (Fin 12) ℂ,
    (∀ u, (Q u).PosSemidef) ∧ (∀ v, (R v).PosSemidef) ∧
    ∀ u v, (Q u * R v).trace = (record (List.ofFn u ++ List.ofFn v) : ℂ)
def throughTime : Prop := (∀ d, ¬ realizes record d) ∧
    ∀ d, 0 < d → (∃ N, ∀ L ≥ N, ¬ fits d (fun w : Word Letter L => record (List.ofFn w))) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (L : ℕ), 0 < L → ∀ q : Word Letter L → ℝ, fits d q → (∑ w, q w) = 1 →
      1 - (1 - δ^2) ^ (((L / k : ℕ) : ℝ) / 2) ≤
        (∑ w, |record (List.ofFn w) - q w|) / 2

/-! ## The Albert cone, its psd lifts and the Hankel blocks of the nine-letter process -/

/-- The cone of squares of the compact Albert algebra. -/
def albertCone : Set Albert := Set.range (fun y => jordan y y)
/-- A complex psd lift of size k: a real space of Hermitian k×k matrices and a real-linear map
sending its psd elements onto the Albert cone. -/
def complexLift (k : ℕ) : Prop := ∃ (S : Submodule ℝ (Mat k)) (χ : S →ₗ[ℝ] Albert),
  (∀ X ∈ S, X.IsHermitian) ∧ χ '' {X | (X : Mat k).PosSemidef} = albertCone
/-- The same with real symmetric matrices. -/
def realLift (k : ℕ) : Prop :=
  ∃ (S : Submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) (χ : S →ₗ[ℝ] Albert),
  (∀ X ∈ S, X.IsSymm) ∧ χ '' {X | (X : Matrix (Fin k) (Fin k) ℝ).PosSemidef} = albertCone
/-- A quaternionic Hermitian matrix is psd when `Re(v* X v) ≥ 0` for every quaternionic vector. -/
def quatPsd {k : ℕ} (X : Matrix (Fin k) (Fin k) (Quaternion ℝ)) : Prop :=
  Xᴴ = X ∧ ∀ v : Fin k → Quaternion ℝ, 0 ≤ (star v ⬝ᵥ (X *ᵥ v)).re
/-- The same with quaternionic Hermitian matrices. -/
def quatLift (k : ℕ) : Prop :=
  ∃ (S : Submodule ℝ (Matrix (Fin k) (Fin k) (Quaternion ℝ))) (χ : S →ₗ[ℝ] Albert),
  (∀ X ∈ S, Xᴴ = X) ∧ χ '' {X | quatPsd (X : Matrix (Fin k) (Fin k) (Quaternion ℝ))} = albertCone
/-- Size-d complex psd factors of the Hankel block `record(uv)`, u of length s and v of length t. -/
def psdFactors (s t d : ℕ) : Prop :=
  ∃ Q : (Fin s → Letter) → Mat d, ∃ R : (Fin t → Letter) → Mat d,
    (∀ u, (Q u).PosSemidef) ∧ (∀ v, (R v).PosSemidef) ∧
    ∀ u v, (Q u * R v).trace = (record (List.ofFn u ++ List.ofFn v) : ℂ)
/-- The octonionic lines `{(x, x m)}` and `0 ⊕ 𝕆`. -/
def slopeLine (m : Oct) : Set (Oct × Oct) := {z | z.2 = omul z.1 m}
def lineAtInfinity : Set (Oct × Oct) := {z | z.1 = 0}
/-- The state after reading w from the maximally mixed state, divided by its trace. -/
def normalizedState (w : List Letter) : Albert := (record w)⁻¹ • w.foldl step ((1 / 3 : ℝ) • unit)
/-- Squares of trace one. -/
def densityStates : Set Albert := {ρ | (∃ y, ρ = jordan y y) ∧ tr ρ = 1}

/-! ## Compared declarations -/

/-- A function with a Zariski-dense quasi-realization has no nonnegative realization. In each finite
CP realization, every minimal-rank idempotent after support compression carries a Jordan
representation in one block. -/
theorem amplitudes_of_realization {A : Type*} [Fintype A] {N d}
    (J : JordanSpace N) (M : Model A N) (p : List A → ℝ) (hp : models M p J) :
    ¬ classicalLaw p ∧ ∀ (x : Mat d) (K : A → List (Mat d)), x.PosSemidef → x.trace = 1 →
    deviceLaw K x = p → ∃ (m : ℕ) (V : Rect d m), 0 < m ∧ m ≤ d ∧ V.conjTranspose * V = 1 ∧
    (∀ w, let y := reached K x w; V * (V.conjTranspose * y * V) * V.conjTranspose = y) ∧
    (∃ y ∈ reach K x, (V.conjTranspose * y * V).PosDef) ∧
    (∃ U, leastCorner M (compress K V) U) ∧ ∀ U, leastCorner M (compress K V) U →
      containsAmplitudes J M (compress K V) (V.conjTranspose * x * V) U := by
  sorry

/-- For a normalized and stationary function with a Zariski-dense quasi-realization whose letter
operators are positive multiples of elements of `coneGroup J`, a finite CP realization exists
exactly when J is not isomorphic to the Albert algebra. A normalized stationary CP realization
attains the least dimension. -/
theorem stationary_memory_classification {A : Type*} [Fintype A] {N : ℕ}
    (J : JordanSpace N) (M : Model A N) (p : List A → ℝ) (hp : models M p J)
    (hstat : ∀ w, (∑ a, p (a :: w)) = p w ∧ (∑ a, p (w ++ [a])) = p w)
    (hletters : ∀ a, ∃ c : ℝ, 0 < c ∧ ∃ g ∈ coneGroup J, M.letter a = c • g) :
    ((∃ d, realizes p d) ↔ ¬ isAlbert J) ∧
    (∀ d, realizes p d ↔ ∃ m ≤ d, ∃ φ, jordanRep (d := m) J φ) ∧
    (∀ d, IsLeast {k | realizes p k} d → stationaryDevice p d) ∧
    (∀ n ≥ 3, (matrixType J ℝ n ∨ matrixType J ℂ n → IsLeast {k | realizes p k} n) ∧
       (matrixType J (Quaternion ℝ) n → IsLeast {k | realizes p k} (2*n))) ∧
    (∀ m ≥ 2, spinType J m → IsLeast {k | realizes p k} (2^(m/2))) := by
  sorry

/-- Zariski-dense quasi-realizations on the Albert algebra exclude finite CP realizations. The
nine-letter process from the maximally mixed state has size-twelve complex positive semidefinite
factors at every Hankel block. For each bound on the bond dimension, purifications
eventually fail to reproduce the marginals, and the total variation distance to all normalized
functions with such purifications tends uniformly to one. -/
theorem albert_record_separation {A : Type*} [Fintype A] {N} (J : JordanSpace N) (M : Model A N)
    (p : List A → ℝ) (hp : models M p J) :
    (isAlbert J → ∀ d, ¬ realizes p d) ∧ recordModel ∧ recordProbabilities ∧
      (∀ s t, cutFactors s t) ∧ throughTime := by
  sorry

/-- The least size of a complex psd lift of the Albert cone is twelve. -/
theorem complex_lift_least_twelve : IsLeast {k | complexLift k} 12 := by
  sorry

/-- Every Hankel block of the nine-letter process with both word lengths large enough has complex
psd rank exactly twelve. -/
theorem cut_psd_rank_twelve : ∃ n₀ : ℕ, ∀ s t, n₀ ≤ s → n₀ ≤ t → IsLeast {d | psdFactors s t d} 12 := by
  sorry

/-- The least size of a real psd lift exists and lies in [14, 17]; the least quaternionic size exists
and lies in [7, 9]. -/
theorem field_lift_ranges : (∃ m, IsLeast {k | realLift k} m ∧ 14 ≤ m ∧ m ≤ 17) ∧
    (∃ m, IsLeast {k | quatLift k} m ∧ 7 ≤ m ∧ m ≤ 9) := by
  sorry

/-- A real subspace of 𝕆² has dimension at most ten if a complex structure on it preserves
its intersections with the line at infinity and every octonionic line `{(x, x m)}`. -/
theorem spread_finrank_le_ten (W : Submodule ℝ (Oct × Oct)) (I : W →ₗ[ℝ] W)
    (hI : ∀ w, I (I w) = -w)
    (hinf : ∀ w : W, (w : Oct × Oct) ∈ lineAtInfinity → (I w : Oct × Oct) ∈ lineAtInfinity)
    (hslope : ∀ (m : Oct) (w : W), (w : Oct × Oct) ∈ slopeLine m → (I w : Oct × Oct) ∈ slopeLine m) :
    Module.finrank ℝ W ≤ 10 := by
  sorry

/-- Word density: the normalized states reached by the nine-letter process are states and are
dense in the state space. -/
theorem word_density :
    Set.range normalizedState ⊆ densityStates ∧ densityStates ⊆ closure (Set.range normalizedState) := by
  sorry

end FiniteMemoryTargets
