module

public import FiniteMemory.Jordan.SpinLower

/-! An off-diagonal Peirce space with at least three real directions forces a faithful Jordan
representation to use at least two dimensions per frame atom. This gives the
quaternionic lower bound from its concrete four-dimensional Peirce spaces. -/

@[expose] public section
noncomputable section

open AlbertSequential Module
open scoped InnerProductSpace BigOperators

namespace FiniteMemory.Jordan.EuclideanJordanData.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : EuclideanJordanData E} {n : ℕ} (F : J.Frame n)

local notation "L" => J.product.product

private theorem exists_cornerClifford (hJ : J.IsSimple) {i j : Fin n} (hij : i ≠ j)
    (hslot : 3 ≤ finrank ℝ (F.slot i j)) :
    let q := F.atom i + F.atom j
    ∃ x : Fin 4 → E, (∀ a, L q (x a) = x a) ∧ (∀ a, L (x a) (x a) = q) ∧
      (∀ a b, a ≠ b → L (x a) (x b) = 0) := by
  let q := F.atom i + F.atom j
  let D := F.difference i j
  let b := stdOrthonormalBasis ℝ (F.slot i j)
  let c := ⟪J.unit, J.unit⟫_ℝ / J.trace J.unit
  have hc : 0 < c := by
    refine div_pos (real_inner_self_pos.mpr hJ.1) ?_
    rw [← J.traceForm_unit]
    exact J.traceForm_self_pos hJ.1
  let z (a : Fin 3) : E := Real.sqrt (2 * c) • (b (a.castLE hslot)).val
  have hz (a : Fin 3) : z a ∈ F.slot i j :=
    (F.slot i j).smul_mem _ (b (a.castLE hslot)).property
  have hform (a b' : Fin 3) : J.traceForm (z a) (z b') / 2 = if a = b' then 1 else 0 := by
    have h := J.inner_eq_unitScale_traceForm hJ (z a) (z b')
    have hb := (orthonormal_iff_ite.mp b.orthonormal) (a.castLE hslot) (b'.castLE hslot)
    have hiff : a.castLE hslot = b'.castLE hslot ↔ a = b' :=
      ⟨fun h => Fin.ext (congrArg (fun k : Fin (finrank ℝ (F.slot i j)) => k.val) h),
        fun h => congrArg (fun k : Fin 3 => k.castLE hslot) h⟩
    change ⟪(b (a.castLE hslot)).val, (b (b'.castLE hslot)).val⟫_ℝ = _ at hb
    simp only [hiff] at hb
    change ⟪Real.sqrt (2 * c) • (b (a.castLE hslot)).val,
      Real.sqrt (2 * c) • (b (b'.castLE hslot)).val⟫_ℝ =
        c * J.traceForm (z a) (z b') at h
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (mul_nonneg (by norm_num) hc.le), hb] at h
    apply mul_left_cancel₀ hc.ne'
    linear_combination -(1 / 2 : ℝ) * h
  have hqD : L q D = D := by
    simp only [q, D, difference, map_add, map_sub, LinearMap.add_apply,
      (F.isAtom i).1, (F.isAtom j).1, F.orthogonal i j hij, F.orthogonal j i hij.symm]
    abel
  have hDD : L D D = q := by
    simp only [q, D, difference, map_sub, LinearMap.sub_apply,
      (F.isAtom i).1, (F.isAtom j).1, F.orthogonal i j hij, F.orthogonal j i hij.symm]
    abel
  have hqz (a : Fin 3) : L q (z a) = z a := by
    simp only [q, map_add, LinearMap.add_apply, F.mul_atom_slot_left (hz a), F.mul_atom_slot_right (hz a)]
    module
  have hzz (a b' : Fin 3) : L (z a) (z b') = (if a = b' then (1 : ℝ) else 0) • q := by
    rw [F.product_same_slot hij (hz a) (hz b'), hform]
  let x : Fin 4 → E := Fin.cases D z
  refine ⟨x, ?_, ?_, ?_⟩
  · intro a
    refine Fin.cases hqD (fun a => ?_) a
    exact hqz a
  · intro a
    refine Fin.cases hDD (fun a => ?_) a
    change L (z a) (z a) = q
    simpa only [ite_true, one_smul] using hzz a a
  · intro a b' hab
    revert b'
    refine Fin.cases ?_ (fun a => ?_) a
    · intro b'
      refine Fin.cases (fun h => (h rfl).elim) (fun b' _ => ?_) b'
      exact F.mul_difference_slot (hz b')
    · intro b'
      refine Fin.cases (fun _ => ?_) (fun b' hab => ?_) b'
      · change L (z a) D = 0
        rw [J.product.commutative, F.mul_difference_slot (hz a)]
      · change L (z a) (z b') = 0
        have hne : a ≠ b' := fun he => hab (congrArg Fin.succ he)
        simpa [hne] using hzz a b'

theorem twice_rank_le_embedding_dim_of_slot {d : ℕ} (e : FaithfulHermitianJordanEmbedding J.product d)
    (hJ : J.IsSimple) {i j : Fin n} (hij : i ≠ j) (hslot : 3 ≤ finrank ℝ (F.slot i j)) :
    2 * J.rank ≤ d := by
  let q := F.atom i + F.atom j
  obtain ⟨x, hxq, hxs, hxo⟩ := F.exists_cornerClifford hJ hij hslot
  have hq : L q q = q := by
    simp only [q, map_add, LinearMap.add_apply, (F.isAtom i).1, (F.isAtom j).1,
      F.orthogonal i j hij, F.orthogonal j i hij.symm, add_zero, zero_add]
  have htq : J.trace q = 2 := by
    change J.trace (F.atom i + F.atom j) = 2
    rw [map_add, J.trace_atom (F.isAtom i), J.trace_atom (F.isAtom j)]
    norm_num
  let V := Fin d → ℂ
  let em : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] End ℂ V := Matrix.toLinAlgEquiv'
  let Q := em (e.map q)
  let W := Q.range
  let A (a : Fin 4) := em (e.map (x a))
  have hPm : (e.map q) * (e.map q) = e.map q := by rw [← e.map_square, hq]
  have hQ : Q * Q = Q := by rw [← map_mul, hPm]
  have hQx (v : W) : Q v.val = v.val := by
    obtain ⟨y, hy⟩ := v.property
    rw [← hy]
    exact LinearMap.congr_fun hQ y
  have hQA (a : Fin 4) : Q * A a * Q = A a := by
    have hU : J.product.quadraticRepresentation q (x a) = x a := by
      rw [J.product.quadraticRepresentation_apply, hq, hxq, hxq]
      module
    have h := e.map_quadratic q (x a)
    rw [hU] at h
    change em (e.map q) * em (e.map (x a)) * em (e.map q) = em (e.map (x a))
    rw [← map_mul, ← map_mul, ← h]
  have hR (a : Fin 4) : Set.MapsTo (A a) W W := by
    intro v _
    refine ⟨A a (Q v), ?_⟩
    exact LinearMap.congr_fun (hQA a) v
  let X (a : Fin 4) : End ℂ W := (A a).restrict (hR a)
  have hs (a : Fin 4) : X a * X a = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (A a * A a) v.val = v.val
    have h : A a * A a = Q := by
      change em (e.map (x a)) * em (e.map (x a)) = em (e.map q)
      rw [← map_mul, ← e.map_square, hxs]
    rw [h, hQx]
  have ha (a b : Fin 4) (hab : a ≠ b) : X a * X b = -(X b * X a) := by
    have h := e.jordan (x a) (x b)
    rw [hxo a b hab, map_zero] at h
    have hz := (smul_eq_zero.mp h.symm).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hA : A a * A b = -(A b * A a) := by
      change em (e.map (x a)) * em (e.map (x b)) = -(em (e.map (x b)) * em (e.map (x a)))
      rw [← map_mul, eq_neg_of_add_eq_zero_left hz, map_neg, map_mul]
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (A a * A b) v.val = (-(A b * A a)) v.val
    rw [hA]
  have hdim : (finrank ℂ W : ℝ) = ((d : ℝ) / J.rank) * 2 := by
    have he := (e.map q).rank_eq_finrank_range_toLin (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d))
    rw [Matrix.toLin_eq_toLin'] at he
    change (e.map q).rank = finrank ℂ W at he
    rw [← he, ← matrixTrace_eq_rank_of_idempotent hPm, embedding_trace e hJ, htq]
  have hr : (0 : ℝ) < J.rank := Nat.cast_pos.mpr (rank_pos_of_simple hJ)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (embedding_dim_pos e hJ)
  have hW : 0 < finrank ℂ W := by
    exact Nat.cast_pos.mp (hdim ▸ mul_pos (div_pos hd hr) (by norm_num : (0 : ℝ) < 2))
  let : Nontrivial W := finrank_pos_iff.mp hW
  have hlow : 4 ≤ finrank ℂ W := spin_finrank_lower_bound X hs ha
  have hh : (4 : ℝ) ≤ finrank ℂ W := by exact_mod_cast hlow
  rw [hdim] at hh
  have hle : (2 : ℝ) * J.rank ≤ d := (le_div_iff₀ hr).mp (by linarith)
  exact_mod_cast hle

end FiniteMemory.Jordan.EuclideanJordanData.Frame
