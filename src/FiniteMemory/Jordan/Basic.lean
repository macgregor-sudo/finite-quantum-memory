module

public import GeneralEJAFrameConnectivity
public import GeneralEJAFrameProjections
public import JordanNormalizedTrace

/-! The simple Euclidean Jordan algebra interface uses the unital Jordan product type of the
`albert-sequential-measurements` dependency and its unique primitive-normalized trace.
Simplicity is the absence of nontrivial ideals. -/

@[expose] public section
noncomputable section

open AlbertSequential
open scoped BigOperators RealInnerProductSpace

namespace FiniteMemory.Jordan

/-- A Euclidean Jordan product on an existing finite-dimensional real space.
The supplied inner product certifies Euclideanity. The canonical trace form is
defined from the product below. -/
structure EuclideanJordanData (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  product : UnitalJordanProduct E
  associative_inner : ∀ x y z, ⟪product.product x y, z⟫ =
    ⟪x, product.product y z⟫

namespace EuclideanJordanData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (J : EuclideanJordanData E)

abbrev unit : E := J.product.unit

abbrev IsSimple : Prop := J.product.IsSimpleJordan

abbrev IsIdempotent (c : E) : Prop := J.product.product c c = c

abbrev IsAtom (c : E) : Prop := J.product.IsPrimitive c

theorem formallyReal : J.product.FormallyReal :=
  J.product.formallyReal_of_associative_inner J.associative_inner

/-- Primitive idempotents have trace one. -/
def trace : E →ₗ[ℝ] ℝ := J.product.canonicalTrace J.associative_inner

theorem trace_eq_formal : J.trace =
    J.product.canonicalTraceOfFormallyReal J.formallyReal :=
  J.product.normalized_trace_unique J.associative_inner _ _
    (J.product.canonicalTrace_primitive J.associative_inner)
    (J.product.canonicalTraceOfFormallyReal_primitive J.formallyReal)

@[simp] theorem trace_atom {c : E} (hc : J.IsAtom c) : J.trace c = 1 :=
  J.product.canonicalTrace_primitive J.associative_inner c hc

def traceForm (x y : E) : ℝ := J.trace (J.product.product x y)

theorem traceForm_comm (x y : E) : J.traceForm x y = J.traceForm y x := by
  unfold traceForm
  rw [J.product.commutative]

theorem traceForm_associative (x y z : E) :
    J.traceForm (J.product.product x y) z = J.traceForm x (J.product.product y z) :=
  J.product.canonicalTrace_associative J.associative_inner x y z

theorem traceForm_self_pos {x : E} (hx : x ≠ 0) : 0 < J.traceForm x x :=
  J.product.canonicalTrace_square_positive J.associative_inner x hx

@[simp] theorem traceForm_unit (x : E) : J.traceForm x J.unit = J.trace x := by
  unfold traceForm
  rw [J.product.commutative, J.product.unit_left]

def traceless : Submodule ℝ E := J.trace.ker

def cone : Set E := J.product.squareCone

def interiorCone : Set E := interior J.cone

def states : Set E := {x ∈ J.cone | J.trace x = 1}

theorem cone_closed : IsClosed J.cone := J.product.squareCone_isClosed J.associative_inner

theorem cone_convex : Convex ℝ J.cone := J.product.squareCone_convex J.associative_inner

def peirceSpace (c : E) (ν : ℝ) : Submodule ℝ E :=
  (J.product.product c - ν • LinearMap.id).ker

theorem mem_peirceSpace {c x : E} {ν : ℝ} :
    x ∈ J.peirceSpace c ν ↔ J.product.product c x = ν • x := by
  change J.product.product c x - ν • x = 0 ↔ _
  exact sub_eq_zero

theorem orthogonal_idempotents_of_inner {c d : E} (hc : J.IsIdempotent c)
    (hd : J.IsIdempotent d) (hcd : ⟪c, d⟫ = 0) :
    d ∈ J.peirceSpace c 0 ∧ J.product.product c d = 0 := by
  have h := J.product.idempotents_product_zero_of_inner_zero J.associative_inner c d hc hd hcd
  exact ⟨J.mem_peirceSpace.mpr (by simpa only [zero_smul] using h), h⟩

theorem atom_compression {c : E} (hc : J.IsAtom c) (x : E) :
    J.product.quadraticRepresentation c x = J.traceForm c x • c :=
  J.product.canonicalTrace_primitive_compression J.associative_inner c x hc

/-- An ordered primitive frame whose entries sum to the unit. -/
structure Frame (n : ℕ) where
  atom : Fin n → E
  isAtom : ∀ i, J.IsAtom (atom i)
  orthogonal : ∀ i j, i ≠ j → J.product.product (atom i) (atom j) = 0
  sum_eq_unit : ∑ i, atom i = J.unit

theorem spectral_resolution (x : E) :
    ∃ (n : ℕ) (F : J.Frame n) (a : Fin n → ℝ), x = ∑ i, a i • F.atom i := by
  obtain ⟨n, a, c, hc, ho, hs, hx⟩ :=
    J.product.primitive_spectral_resolution J.associative_inner x
  exact ⟨n, ⟨c, hc, ho, hs⟩, a, hx⟩

theorem exists_frame : ∃ n, Nonempty (J.Frame n) := by
  obtain ⟨n, F, _, _⟩ := J.spectral_resolution J.unit
  exact ⟨n, ⟨F⟩⟩

def rank : ℕ := Classical.choose J.exists_frame

theorem trace_unit_eq_frame_size {n : ℕ} (F : J.Frame n) : J.trace J.unit = n := by
  rw [← F.sum_eq_unit, map_sum]
  simp [J.trace_atom (F.isAtom _)]

theorem frame_size_eq_rank {n : ℕ} (F : J.Frame n) : n = J.rank := by
  obtain ⟨G⟩ := Classical.choose_spec J.exists_frame
  exact_mod_cast (J.trace_unit_eq_frame_size F).symm.trans (J.trace_unit_eq_frame_size G)

@[simp] theorem trace_unit : J.trace J.unit = J.rank := by
  obtain ⟨F⟩ := Classical.choose_spec J.exists_frame
  exact J.trace_unit_eq_frame_size F

theorem spectral_resolution_at_rank (x : E) :
    ∃ (F : J.Frame J.rank) (a : Fin J.rank → ℝ), x = ∑ i, a i • F.atom i := by
  obtain ⟨n, F, a, h⟩ := J.spectral_resolution x
  have hn := J.frame_size_eq_rank F
  subst n
  exact ⟨F, a, h⟩

end EuclideanJordanData
end FiniteMemory.Jordan
