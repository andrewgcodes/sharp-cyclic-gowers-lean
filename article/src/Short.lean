import ShortRows

/-! Uniform short representations, §7–§10. The row and kernel bases, projections,
integer decompositions and section for arbitrary equation labels all use one
pivot minor, including the empty one. For a finite index type the section is
also given below as an explicit integer matrix divided by D. -/

namespace Cyclic.Short

open Matrix
variable {ι : Type} {d B n : ℕ} {A : ι → Fin d → ℤ}

namespace Pivot

variable [DecidableEq ι] (p : Pivot A B)

def sectionMatrix : Matrix (Fin d) ι ℤ :=
  Matrix.of fun j u => ∑ i, if p.row i = u then p.C j i else 0

theorem sectionMatrix_le (j : Fin d) (u : ι) :
    (p.sectionMatrix j u).natAbs ≤ height d B := by
  by_cases h : u ∈ Set.range p.row
  · obtain ⟨i,rfl⟩ := h
    simpa [sectionMatrix, p.row.injective.eq_iff] using p.C_le j i
  · simp [sectionMatrix, show ∀ t, p.row t ≠ u from fun t ht => h ⟨t,ht⟩]

variable [Fintype ι]

theorem sectionMatrix_num (b : ι → ℤ) : p.sectionMatrix *ᵥ b = p.num b := by
  funext j
  simp only [sectionMatrix, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.of_apply,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp
  rfl

theorem sectionMatrix_mul : p.sectionMatrix * Matrix.of A = p.C * p.R := by
  ext i j
  exact congrFun (p.sectionMatrix_num (fun u => A u j)) i

theorem matrix_identity :
    Matrix.of A * p.sectionMatrix * Matrix.of A = (p.D : ℤ) • Matrix.of A := by
  rw [Matrix.mul_assoc, p.sectionMatrix_mul, ← Matrix.mul_assoc]
  ext i j
  exact (p.reconstruct_row i j).symm

end Pivot

theorem short_section_matrix [Fintype ι] (A : Matrix ι (Fin d) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ (D : ℕ) (S : Matrix (Fin d) ι ℤ), 0 < D ∧ D ≤ height d B ∧
      (∀ i j, (S i j).natAbs ≤ height d B) ∧ A * S * A = (D : ℤ) • A ∧
      ∀ i j, (((D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) - S * A) i j).natAbs ≤ bound d B := by
  classical
  obtain ⟨p⟩ := exists_pivot A hA
  refine ⟨p.D,p.sectionMatrix,p.D_pos,p.D_le,p.sectionMatrix_le,p.matrix_identity,?_⟩
  intro i j
  have h : p.sectionMatrix * A = p.C * p.R := p.sectionMatrix_mul
  rw [h]
  exact p.proj_le j i

#print axioms Pivot.matrix_identity
#print axioms short_section_matrix

end Cyclic.Short
