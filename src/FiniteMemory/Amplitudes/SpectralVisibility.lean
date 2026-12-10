module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section

open Module Polynomial

namespace FiniteMemory.Amplitudes

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V]

private theorem polynomial_preserves (A : End K E) (R : Submodule K E)
    (hA : ∀ x ∈ R, A x ∈ R) (p : K[X]) (x : E) (hx : x ∈ R) :
    aeval A p x ∈ R := by
  have hp (n : ℕ) : (A ^ n) x ∈ R := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hA _ ih
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa using R.add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
    exact R.smul_mem _ (hp n)

/-- Interpolation recovers every distinct spectral component of a vector in an invariant
subspace, without an invariant complement or an orthogonal eigenbasis. -/
theorem spectralComponent_mem (A : End K E) (R : Submodule K E)
    (hA : ∀ x ∈ R, A x ∈ R) (s : Finset K) (y : K → E)
    (hy : ∀ a ∈ s, A (y a) = a • y a) (hs : ∑ a ∈ s, y a ∈ R)
    {b : K} (hb : b ∈ s) : y b ∈ R := by
  classical
  let p := Lagrange.basis s id b
  have h := polynomial_preserves A R hA p _ hs
  rw [map_sum] at h
  suffices he : (∑ a ∈ s, (aeval A p) (y a)) = y b by rwa [he] at h
  rw [Finset.sum_eq_single b]
  · rw [End.aeval_apply_of_mem_apply_eq_smul (hy _ hb)]
    have he : p.eval b = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hb
    rw [he, one_smul]
  · intro a ha hab
    rw [End.aeval_apply_of_mem_apply_eq_smul (hy _ ha)]
    have he : p.eval a = 0 := Lagrange.eval_basis_of_ne (v := id) hab.symm ha
    rw [he, zero_smul]
  · exact fun h => (h hb).elim

/-- A spectral component detected by a quotient observable survives as a quotient eigenvector. -/
theorem hasEigenvalue_of_visibleComponent (A : End K E) (B : End K V) (R : Submodule K E)
    (hA : ∀ x ∈ R, A x ∈ R) (q : R →ₗ[K] V)
    (intertwine : ∀ x : R, B (q x) = q ⟨A x, hA x x.property⟩)
    (τ : E →ₗ[K] K) (u : V →ₗ[K] K) (obs : ∀ x : R, τ x = u (q x))
    (s : Finset K) (y : K → E) (hy : ∀ a ∈ s, A (y a) = a • y a)
    (hs : ∑ a ∈ s, y a ∈ R) {b : K} (hb : b ∈ s) (vis : τ (y b) ≠ 0) :
    B.HasEigenvalue b := by
  let z : R := ⟨y b, spectralComponent_mem A R hA s y hy hs hb⟩
  apply End.hasEigenvalue_of_hasEigenvector (x := q z)
  constructor
  · rw [End.mem_eigenspace_iff, intertwine, ← map_smul]
    exact congrArg q (Subtype.ext (hy _ hb))
  · intro h
    apply vis
    change τ (z : E) = 0
    rw [obs, h, map_zero]

private theorem map_polynomial (A : End K E) (B : End K V) (q : E →ₗ[K] V)
    (h : ∀ x, q (A x) = B (q x)) (p : K[X]) (x : E) :
    q (aeval A p x) = aeval B p (q x) := by
  have hp (n : ℕ) : q ((A ^ n) x) = (B ^ n) (q x) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, h, ih]
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    simp [← C_mul_X_pow_eq_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, hp]

/-- Every eigenvalue of an invariant subquotient belongs to the ambient spectral support. -/
theorem quotientEigenvalue_mem (A : End K E) (B : End K V) (R : Submodule K E)
    (hA : ∀ x ∈ R, A x ∈ R) (q : R →ₗ[K] V) (onto : Function.Surjective q)
    (intertwine : ∀ x : R, q ⟨A x, hA x x.property⟩ = B (q x))
    (s : Finset K) (decomp : ∀ x : R, ∃ y : K → E,
      (∀ a ∈ s, A (y a) = a • y a) ∧ ∑ a ∈ s, y a = (x : E))
    {b : K} (hb : B.HasEigenvalue b) : b ∈ s := by
  classical
  obtain ⟨v, hv⟩ := hb.exists_hasEigenvector
  obtain ⟨x, hx⟩ := onto v
  obtain ⟨y, hy, hsum⟩ := decomp x
  by_contra hn
  let p := Lagrange.basis (insert b s) id b
  have he₁ : p.eval b = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (by simp)
  have he₀ (a) (ha : a ∈ s) : p.eval a = 0 :=
    Lagrange.eval_basis_of_ne (v := id) (fun e => hn (e ▸ ha)) (Finset.mem_insert_of_mem ha)
  let Ar := A.restrict (fun x hx => hA x hx)
  have kill : aeval Ar p x = 0 := by
    apply Subtype.ext
    have he := map_polynomial Ar A R.subtype (fun _ => rfl) p x
    change (aeval Ar p x : E) = 0
    rw [show (aeval Ar p x : E) = aeval A p (x : E) from he, ← hsum, map_sum]
    exact Finset.sum_eq_zero fun a ha => by
      rw [End.aeval_apply_of_mem_apply_eq_smul (hy a ha), he₀ a ha, zero_smul]
  have he := map_polynomial Ar B q intertwine p x
  rw [kill, map_zero, hx, End.aeval_apply_of_hasEigenvector hv, he₁, one_smul] at he
  exact hv.2 he.symm

end FiniteMemory.Amplitudes
