import SharpDefs
import ShortProjection

/-! Rank is unchanged by casting an integer matrix to a characteristic-zero
domain. A pivot gives both the nonzero minor and a factorization of a
nonzero integer multiple, including when the rank is zero. -/

noncomputable section
namespace Cyclic.Sharp.Ext
open Finset Matrix Module
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {ι κ : Type} {d m n B : ℕ}

def entries [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) :=
  univ.sup fun i => univ.sup fun j => (M i j).natAbs

lemma le_entries [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) (i j) :
    (M i j).natAbs ≤ entries M := by
  apply le_trans _ (le_sup (f := fun i => univ.sup fun j => (M i j).natAbs) (mem_univ i))
  exact le_sup (f := fun j => (M i j).natAbs) (mem_univ j)

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
variable {M : Matrix ι (Fin d) ℤ}

omit [IsDomain R] in
lemma det_minor (p : Short.Pivot M.row B) :
    ((M.map (fun a => (a:R))).submatrix p.row p.col).det ≠ 0 := by
  change ((M.submatrix p.row p.col).map (fun a => (a:R))).det ≠ 0
  rw [← Int.cast_det]
  exact Int.cast_ne_zero.mpr p.det_ne

lemma pivot_rank (p : Short.Pivot M.row B) :
    (M.map (fun a => (a:R))).rank = p.k := by
  let A := M.map (fun a => (a:R))
  let X := Matrix.of (fun i j => (p.coeff (M.row i) j : R))
  let Y := A.submatrix p.row id
  have h : (p.D:R) • A = X*Y := by
    ext i j
    have e := congrArg (fun a : ℤ => (a:R)) (p.reconstruct_row i j)
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sum] at e
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    exact e
  apply le_antisymm
  · have hd : (p.D:R) ∈ nonZeroDivisors R :=
      mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr p.D_pos.ne')
    rw [← Matrix.rank_smul_of_mem_nonZeroDivisors A hd,h]
    exact (Matrix.rank_mul_le_left X Y).trans (X.rank_le_card_width.trans_eq (Fintype.card_fin _))
  · have h₁ := Matrix.rank_submatrix_le A p.row p.col
    rw [Matrix.rank_of_det_ne_zero (det_minor (R := R) p),Fintype.card_fin] at h₁
    exact h₁

lemma pivot_rank_int (p : Short.Pivot M.row B) : M.rank = p.k := by
  have he := pivot_rank (R := ℤ) p
  have hm : M.map (fun a => (a:ℤ)) = M := by ext; simp
  simpa only [Int.cast_id,hm] using he

lemma rank_cast [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) :
    (M.map (fun a => (a:R))).rank = M.rank := by
  let e := (Fintype.equivFin κ).symm
  let A := M.submatrix (Equiv.refl ι) e
  obtain ⟨p⟩ := Short.exists_pivot A.row (le_entries A)
  have he : (A.map (fun a => (a:R))).rank = A.rank :=
    (pivot_rank p).trans (pivot_rank_int p).symm
  change ((M.map (fun a => (a:R))).submatrix (Equiv.refl ι) e).rank =
    (M.submatrix (Equiv.refl ι) e).rank at he
  rwa [Matrix.rank_submatrix,Matrix.rank_submatrix] at he

theorem rank_rat [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) :
    (M.map (fun a => (a:ℚ))).rank = M.rank := rank_cast M

theorem rank_real [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ) :
    (M.map (fun a => (a:ℝ))).rank = M.rank := rank_cast M

#print axioms rank_cast
#print axioms rank_rat
#print axioms rank_real

end Cyclic.Sharp.Ext
end
