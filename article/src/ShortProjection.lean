import ShortSolve

/-! The scaled projection π = (D I - C R)ᵀ. Its kernel over ℚ is exactly
the span of the specified rows. Recovering a witness uses the very same
minor as solving the rectangular system. -/

namespace Cyclic.Short

open Matrix
variable {ι V : Type} {d B L n : ℕ} {A : ι → Fin d → ℤ}

namespace Pivot

variable (p : Pivot A B)

def proj : Matrix (Fin d) (Fin d) ℤ := ((p.D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) - p.C * p.R)ᵀ

theorem proj_le (i j : Fin d) : (p.proj i j).natAbs ≤ bound d B := by
  rw [proj, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.mul_apply, bound, add_mul, one_mul]
  refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add ?_ ?_)
  · split_ifs <;> simp [p.D_le]
  · rw [mul_assoc, mul_comm B]
    refine (sum_bound _ (B := height d B * B) ?_).trans (Nat.mul_le_mul_right _ p.le)
    intro t
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (p.C_le _ _) (p.entries _ _)

theorem proj_vec_le (x : Fin d → ℤ) (hx : ∀ j, (x j).natAbs ≤ L) (i : Fin d) :
    ((p.proj *ᵥ x) i).natAbs ≤ d * (bound d B * L) := by
  apply sum_bound (fun j => p.proj i j * x j)
  intro j
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (p.proj_le _ _) (hx j)

theorem proj_mulVec (x : Fin d → ℤ) :
    p.proj *ᵥ x = (p.D : ℤ) • x - p.coeff x ᵥ* p.R := by
  rw [proj, Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
    ← Matrix.vecMul_vecMul]
  rfl

theorem proj_kills (i : ι) : p.proj *ᵥ A i = 0 := by
  rw [p.proj_mulVec, sub_eq_zero]
  funext j
  exact p.reconstruct_row i j

theorem proj_rat_matrix : p.proj.map (fun z => (z : ℚ)) =
      ((p.D : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) -
        p.C.map (fun z => (z : ℚ)) * p.R.map (fun z => (z : ℚ)))ᵀ := by
    ext i j
    simp only [proj, Matrix.map_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Matrix.one_apply, Int.cast_sub, Int.cast_mul, Int.cast_sum,
      Int.cast_natCast, apply_ite Int.cast, Int.cast_one, Int.cast_zero]

theorem proj_rat (x : Fin d → ℚ) :
    (p.proj.map fun z => (z : ℚ)) *ᵥ x = (p.D : ℚ) • x -
      (x ᵥ* (p.C.map (fun z => (z : ℚ)))) ᵥ* (p.R.map (fun z => (z : ℚ))) := by
  rw [p.proj_rat_matrix, Matrix.mulVec_transpose, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.vecMul_vecMul]

theorem row_comb_mem (a : Fin p.k → ℚ) :
    a ᵥ* (p.R.map fun z => (z : ℚ)) ∈ Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  rw [← p.span, Matrix.vecMul_eq_sum, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨a,rfl⟩

theorem proj_zero_iff (x : Fin d → ℚ) :
    (p.proj.map fun z => (z : ℚ)) *ᵥ x = 0 ↔
      x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  rw [p.proj_rat, sub_eq_zero, eq_comm]
  refine ⟨fun h => ?_, p.reconstruct_rat x⟩
  rw [← Submodule.smul_mem_iff _ p.D_ne, ← h]
  exact p.row_comb_mem _

theorem ker_proj :
    LinearMap.ker (p.proj.map (fun z => (z : ℚ))).mulVecLin =
      Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  ext x
  exact p.proj_zero_iff x

theorem proj_zero_int_iff (x : Fin d → ℤ) :
    p.proj *ᵥ x = 0 ↔ rat x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  rw [← p.proj_zero_iff]
  have h : (p.proj.map fun z => (z : ℚ)) *ᵥ rat x = rat (p.proj *ᵥ x) := by
    ext i
    simp [Matrix.mulVec_apply, dotProduct, rat]
  rw [h]
  simp [funext_iff, rat]

/-- Projection with rational entries, obtained by dividing the integer
matrix by its common denominator. -/
def project : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  (p.D : ℚ)⁻¹ • (p.proj.map (fun z => (z : ℚ))).mulVecLin

theorem residual_mem (x : Fin d → ℚ) :
    x - p.project x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  rw [project, LinearMap.smul_apply, Matrix.mulVecLin_apply, p.proj_rat, smul_sub,
    inv_smul_smul₀ p.D_ne, sub_sub_cancel]
  exact Submodule.smul_mem _ _ (p.row_comb_mem _)

theorem project_zero_iff (x : Fin d → ℚ) :
    p.project x = 0 ↔ x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  rw [project, LinearMap.smul_apply, smul_eq_zero, or_iff_right (inv_ne_zero p.D_ne),
    Matrix.mulVecLin_apply, p.proj_zero_iff]

theorem project_idem (x : Fin d → ℚ) : p.project (p.project x) = p.project x := by
  have h := (p.project_zero_iff _).mpr (p.residual_mem x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- No shortness hypothesis on the output map is used. -/
theorem factor [AddCommGroup V] [Module ℚ V] (Z : (Fin d → ℚ) →ₗ[ℚ] V)
    (hZ : ∀ i, Z (rat (A i)) = 0) :
    ∃ Z' : (Fin d → ℚ) →ₗ[ℚ] V,
      Z = Z'.comp (p.proj.map (fun z => (z : ℚ))).mulVecLin := by
  have hker : Submodule.span ℚ (Set.range (fun i => rat (A i))) ≤ LinearMap.ker Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hZ i
  refine ⟨(p.D : ℚ)⁻¹ • Z, LinearMap.ext fun x => ?_⟩
  have h := LinearMap.mem_ker.mp (hker (p.residual_mem x))
  rw [map_sub, sub_eq_zero, project, LinearMap.smul_apply, map_smul] at h
  exact h

end Pivot

theorem short_projection (A : ι → Fin d → ℤ) (hA : ∀ i j, (A i j).natAbs ≤ B) :
    ∃ P : Matrix (Fin d) (Fin d) ℤ, (∀ i j, (P i j).natAbs ≤ bound d B) ∧
      LinearMap.ker (P.map (fun z => (z : ℚ))).mulVecLin =
        Submodule.span ℚ (Set.range (fun i => rat (A i))) := by
  obtain ⟨p⟩ := exists_pivot A hA
  exact ⟨p.proj, p.proj_le, p.ker_proj⟩

theorem short_projection_bits (S : Set (Fin d → ℤ)) (hn : 2 ≤ n) (hd : d ≤ n)
    (hS : ∀ x ∈ S, ∀ j, (x j).natAbs ≤ 2^n) :
    ∃ P : Matrix (Fin d) (Fin d) ℤ, (∀ i j, (P i j).natAbs ≤ 2^(n^5)) ∧
      LinearMap.ker (P.map (fun z => (z : ℚ))).mulVecLin =
        Submodule.span ℚ ((fun u i => (u i : ℚ)) '' S) := by
  obtain ⟨P,hP,hker⟩ := short_projection (fun x : S => x.1) (fun x => hS x x.2)
  rw [Set.image_eq_range]
  exact ⟨P, fun i j => (hP i j).trans (bound_le hn hd (le_refl (2^n))), hker⟩

#print axioms Pivot.proj_zero_iff
#print axioms Pivot.proj_zero_int_iff
#print axioms Pivot.project_idem
#print axioms Pivot.factor
#print axioms short_projection
#print axioms short_projection_bits

end Cyclic.Short
