import ShortPivot

/-! A single linear map on right hand sides, restricting to a section on
the image. The formulas look only at the k pivot rows and have common
denominator D, even if there are arbitrarily many other equations. -/

namespace Cyclic.Short

open Matrix
variable {ι : Type} {d B L n : ℕ} {A : ι → Fin d → ℤ}

namespace Pivot

variable (p : Pivot A B)

theorem D_ne : (p.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.D_pos.ne'

/-- Integer numerator of the solution, using just the selected equations. -/
def num (b : ι → ℤ) : Fin d → ℤ := p.C *ᵥ (b ∘ p.row)

/-- Rational section, extended linearly to all right hand sides. -/
def lift : (ι → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  (p.D : ℚ)⁻¹ • ((p.C.map fun x => (x : ℚ)).mulVecLin.comp
    (LinearMap.funLeft ℚ ℚ p.row))

theorem lift_apply (b : ι → ℚ) (j : Fin d) :
    p.lift b j = (p.D : ℚ)⁻¹ * ∑ i, (p.C j i : ℚ) * b (p.row i) := rfl

theorem lift_num (b : ι → ℤ) (j : Fin d) :
    p.lift (fun i => (b i : ℚ)) j = (p.num b j : ℚ) / p.D := by
  rw [p.lift_apply, div_eq_inv_mul]
  simp only [num, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Function.comp_apply,
    Int.cast_sum, Int.cast_mul]

theorem num_le_of (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ L) (j : Fin d) :
    (p.num b j).natAbs ≤ p.k * (height d B * L) := by
  apply sum_bound (fun i => p.C j i * b (p.row i))
  intro i
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (p.C_le _ _) (hb _)

theorem num_le (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ B) (j : Fin d) :
    (p.num b j).natAbs ≤ bound d B := by
  refine (p.num_le_of b hb j).trans ((Nat.mul_le_mul_right _ p.le).trans ?_)
  rw [mul_comm (height d B) B, ← mul_assoc, bound, add_mul, one_mul]
  omega

theorem num_off (b : ι → ℤ) {j : Fin d} (hj : j ∉ Set.range p.col) : p.num b j = 0 := by
  simp [num, Matrix.mulVec_apply, dotProduct, p.C_off hj]

theorem lift_off (b : ι → ℚ) {j : Fin d} (hj : j ∉ Set.range p.col) : p.lift b j = 0 := by
  simp [p.lift_apply, p.C_off hj]

/-- The defining right-inverse identity, pointwise and over the full index set. -/
theorem lift_solves (b : ι → ℚ)
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j = b i) (u : ι) :
    ∑ j, (A u j : ℚ) * p.lift b j = b u := by
  obtain ⟨x, hx⟩ := h
  have hR : b ∘ p.row = (p.R.map (fun z => (z : ℚ))) *ᵥ x := by
    ext i
    exact (hx (p.row i)).symm
  change rat (A u) ⬝ᵥ ((p.D : ℚ)⁻¹ • (p.C.map (fun z => (z : ℚ))) *ᵥ (b ∘ p.row)) = b u
  rw [hR, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    p.reconstruct_rat _ (Submodule.subset_span (Set.mem_range_self u)), smul_dotProduct,
    inv_smul_smul₀ p.D_ne]
  exact hx u

theorem num_solves (b : ι → ℤ)
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j = b i) (u : ι) :
    ∑ j, A u j * p.num b j = (p.D : ℤ) * b u := by
  have e := p.lift_solves (fun i => (b i : ℚ)) h u
  simp only [p.lift_num, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul] at e
  apply Int.cast_injective (α := ℚ)
  rw [← div_eq_mul_inv, div_eq_iff p.D_ne] at e
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [e, mul_comm]

/-- Matrix notation for the simultaneous section identity A S A = A. -/
theorem section_identity :
    let M := (Matrix.of A).map (fun z => (z : ℚ))
    M.mulVecLin.comp (p.lift.comp M.mulVecLin) = M.mulVecLin := by
  intro M
  apply LinearMap.ext
  intro x
  funext i
  exact p.lift_solves (M.mulVecLin x) ⟨x, fun _ => rfl⟩ i

end Pivot

theorem short_solve (A : ι → Fin d → ℤ) (b : ι → ℤ) (hA : ∀ i j, (A i j).natAbs ≤ B)
    (hb : ∀ i, (b i).natAbs ≤ B)
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j = b i) :
    ∃ (D : ℕ) (z : Fin d → ℤ), 0 < D ∧ D ≤ bound d B ∧
      (∀ j, (z j).natAbs ≤ bound d B) ∧ ∀ i, ∑ j, A i j * z j = (D : ℤ) * b i := by
  obtain ⟨p⟩ := exists_pivot A hA
  exact ⟨p.D, p.num b, p.D_pos, p.D_le.trans height_le_bound, p.num_le b hb, p.num_solves b h⟩

theorem short_solve_bits (A : ι → Fin d → ℤ) (b : ι → ℤ) (hn : 2 ≤ n) (hd : d ≤ n)
    (hA : ∀ i j, (A i j).natAbs ≤ 2^n) (hb : ∀ i, (b i).natAbs ≤ 2^n)
    (h : ∃ x : Fin d → ℚ, ∀ i, ∑ j, (A i j : ℚ) * x j = b i) :
    ∃ (D : ℕ) (z : Fin d → ℤ), 0 < D ∧ D ≤ 2^(n^5) ∧
      (∀ j, (z j).natAbs ≤ 2^(n^5)) ∧ ∀ i, ∑ j, A i j * z j = (D : ℤ) * b i := by
  obtain ⟨D, z, hpos, hD, hz, hs⟩ := short_solve A b hA hb h
  have hbound := bound_le hn hd (le_refl (2^n))
  exact ⟨D, z, hpos, hD.trans hbound, fun j => (hz j).trans hbound, hs⟩

/-- Restrict arbitrary equation labels to a set. The solve imposes nothing outside it. -/
theorem short_solve_on (S : Set ι) (A : ι → Fin d → ℤ) (b : ι → ℤ)
    (hA : ∀ i ∈ S, ∀ j, (A i j).natAbs ≤ B) (hb : ∀ i ∈ S, (b i).natAbs ≤ B)
    (h : ∃ x : Fin d → ℚ, ∀ i ∈ S, ∑ j, (A i j : ℚ) * x j = b i) :
    ∃ (D : ℕ) (z : Fin d → ℤ), 0 < D ∧ D ≤ bound d B ∧
      (∀ j, (z j).natAbs ≤ bound d B) ∧ ∀ i ∈ S, ∑ j, A i j * z j = (D : ℤ) * b i := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨D,z,hpos,hD,hz,hs⟩ := short_solve (fun i : S => A i) (fun i => b i)
    (fun i => hA i i.2) (fun i => hb i i.2) ⟨x, fun i => hx i i.2⟩
  exact ⟨D, z, hpos, hD, hz, fun i hi => hs ⟨i,hi⟩⟩

#print axioms Pivot.section_identity
#print axioms Pivot.num_solves
#print axioms short_solve
#print axioms short_solve_bits
#print axioms short_solve_on

end Cyclic.Short
