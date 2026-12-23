import ShortProjection

/-! Actual column and kernel bases chosen using the original pivot minor.
The denominator for both coordinate systems is still D. -/

namespace Cyclic.Short

open Matrix Module
variable {ι : Type} {d B : ℕ} {A : ι → Fin d → ℤ}

def rationalMatrix (A : ι → Fin d → ℤ) : Matrix ι (Fin d) ℚ :=
  (Matrix.of A).map (fun z => (z : ℚ))

namespace Pivot

variable (p : Pivot A B)

theorem rank_eq : p.k = finrank ℚ (Submodule.span ℚ (Set.range (fun i => rat (A i)))) := by
  rw [← p.span, finrank_span_eq_card p.basis, Fintype.card_fin]

theorem column_basis : LinearIndependent ℚ ((rationalMatrix A).col ∘ p.col) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ p.row)
  apply Matrix.linearIndependent_cols_of_det_ne_zero
    (A := p.minor.map (fun z => (z : ℚ)))
  rw [← Int.cast_det]
  exact Int.cast_ne_zero.mpr p.det_ne

theorem column_coords (b : ι → ℚ) (hb : b ∈ (rationalMatrix A).mulVecLin.range) :
    ∑ i, p.lift b (p.col i) • (rationalMatrix A).col (p.col i) = b := by
  obtain ⟨x,rfl⟩ := hb
  set b := (rationalMatrix A).mulVecLin x
  refine (Fintype.sum_of_injective p.col p.col.injective _
    (fun j => p.lift b j • (rationalMatrix A).col j)
    (fun _ hj => by rw [p.lift_off b hj, zero_smul]) (fun _ => rfl)).trans ?_
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm (p.lift b _)]
  exact p.lift_solves b ⟨x, fun _ => rfl⟩ i

theorem column_span :
    Submodule.span ℚ (Set.range ((rationalMatrix A).col ∘ p.col)) =
      (rationalMatrix A).mulVecLin.range := by
  apply Submodule.span_eq_of_le
  · rw [Matrix.range_mulVecLin]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self _)
  intro b hb
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨p.lift b ∘ p.col, p.column_coords b hb⟩

theorem proj_free_col {j : Fin d} (hj : j ∉ Set.range p.col) (i : Fin d) :
    p.proj i j = if j = i then (p.D : ℤ) else 0 := by
  rw [proj, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.mul_apply]
  simp [p.C_off hj]

theorem proj_pivot_row (t : Fin p.k) (j : Fin d) : p.proj (p.col t) j = 0 := by
  rw [proj, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, sub_eq_zero, Matrix.mul_apply]
  by_cases hj : j ∈ Set.range p.col
  · obtain ⟨s,rfl⟩ := hj
    have h := congrArg (fun M : Matrix (Fin p.k) (Fin p.k) ℤ => M s t) p.adj_mul_minor.symm
    simp only [p.col.injective.eq_iff, p.C_col]
    exact h
  · simp [p.C_off hj, show j ≠ p.col t from fun e => hj ⟨t,e.symm⟩]

theorem proj_row_ker (j : Fin d) :
    rat (p.proj.row j) ∈ (rationalMatrix A).mulVecLin.ker := by
  rw [LinearMap.mem_ker]
  funext i
  change rat (A i) ⬝ᵥ rat (p.proj.row j) = 0
  rw [dotProduct_comm]
  have h := congrArg (fun z : ℤ => (z : ℚ)) (congrFun (p.proj_kills i) j)
  simp only [Matrix.mulVec_apply, dotProduct, Int.cast_sum, Int.cast_mul, Pi.zero_apply, Int.cast_zero] at h
  exact h

/-- A kernel vector is recovered from its free coordinates. -/
theorem kernel_coords_all (x : Fin d → ℚ) (hx : x ∈ (rationalMatrix A).mulVecLin.ker) :
    ∑ j, x j • rat (p.proj.row j) = (p.D : ℚ) • x := by
  have hR : p.R.map (fun z => (z : ℚ)) *ᵥ x = 0 := by
    funext i
    exact congrFun (LinearMap.mem_ker.mp hx) (p.row i)
  change ∑ j, x j • (p.proj.map (fun z => (z : ℚ))) j = _
  rw [← Matrix.vecMul_eq_sum, ← Matrix.mulVec_transpose, p.proj_rat_matrix,
    Matrix.transpose_transpose, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero, sub_zero]

/-- Index the unused coordinates without any decidability assumptions on ι. -/
noncomputable def freeEquiv : Fin (d - p.k) ≃ {j // j ∉ Set.range p.col} := by
  classical
  have hc : Fintype.card {j // j ∉ Set.range p.col} = d - p.k := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ Set.range p.col),
      Fintype.card_range p.col, Fintype.card_fin, Fintype.card_fin]
  exact (Fintype.equivFinOfCardEq hc).symm

noncomputable def free : Fin (d - p.k) ↪ Fin d :=
  p.freeEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem free_range : Set.range p.free = (Set.range p.col)ᶜ := by
  classical
  unfold free
  ext j
  simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.subtype_apply, Set.mem_compl_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact (p.freeEquiv i).property
  · intro hj
    exact ⟨p.freeEquiv.symm ⟨j,hj⟩, congrArg Subtype.val (p.freeEquiv.apply_symm_apply ⟨j,hj⟩)⟩

theorem free_off (i : Fin (d - p.k)) : p.free i ∉ Set.range p.col := by
  change p.free i ∈ (Set.range p.col)ᶜ
  rw [← p.free_range]
  exact Set.mem_range_self _

noncomputable def kernelRow (i : Fin (d - p.k)) : Fin d → ℤ := p.proj.row (p.free i)

theorem kernelRow_le (i : Fin (d - p.k)) (j : Fin d) : (p.kernelRow i j).natAbs ≤ bound d B :=
  p.proj_le _ _

theorem kernel_coords (x : Fin d → ℚ) (hx : x ∈ (rationalMatrix A).mulVecLin.ker) :
    ∑ i, x (p.free i) • rat (p.kernelRow i) = (p.D : ℚ) • x := by
  rw [← p.kernel_coords_all x hx]
  refine Fintype.sum_of_injective p.free p.free.injective _ _ ?_ (fun _ => rfl)
  intro j hj
  rw [p.free_range, Set.notMem_compl_iff] at hj
  obtain ⟨t, rfl⟩ := hj
  have hz : rat (p.proj.row (p.col t)) = 0 := by
    funext i
    simp [rat, p.proj_pivot_row]
  rw [hz, smul_zero]

theorem kernel_basis : LinearIndependent ℚ (fun i => rat (p.kernelRow i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg (p.free i)
  simp [Finset.sum_apply, rat, kernelRow, p.proj_free_col (p.free_off i),
    p.free.injective.eq_iff, p.D_ne] at hi
  exact hi

theorem kernel_span : Submodule.span ℚ (Set.range (fun i => rat (p.kernelRow i))) =
    (rationalMatrix A).mulVecLin.ker := by
  apply Submodule.span_eq_of_le
  · rintro _ ⟨i,rfl⟩
    exact p.proj_row_ker _
  intro x hx
  rw [← Submodule.smul_mem_iff _ p.D_ne, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨x ∘ p.free, p.kernel_coords x hx⟩

/-- The complementary projection used to split a map into a part
factoring through A and a part tested only on its kernel. -/
def kerProject : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  LinearMap.id - p.lift.comp (rationalMatrix A).mulVecLin

theorem kerProject_apply (x : Fin d → ℚ) :
    p.kerProject x =
      (p.D : ℚ)⁻¹ • ((p.proj.map fun z => (z : ℚ))ᵀ *ᵥ x) := by
  rw [p.proj_rat_matrix, Matrix.transpose_transpose, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, smul_sub, inv_smul_smul₀ p.D_ne]
  rfl

theorem kerProject_mem (x : Fin d → ℚ) : p.kerProject x ∈ (rationalMatrix A).mulVecLin.ker := by
  rw [LinearMap.mem_ker, kerProject, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_sub, sub_eq_zero]
  exact (LinearMap.congr_fun p.section_identity x).symm

theorem kerProject_fixed (x : Fin d → ℚ) (hx : x ∈ (rationalMatrix A).mulVecLin.ker) :
    p.kerProject x = x := by
  simp [kerProject, LinearMap.mem_ker.mp hx]

theorem kerProject_range : p.kerProject.range = (rationalMatrix A).mulVecLin.ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact p.kerProject_mem x
  · exact fun x hx => ⟨x,p.kerProject_fixed x hx⟩

theorem kerProject_idem (x : Fin d → ℚ) : p.kerProject (p.kerProject x) = p.kerProject x :=
  p.kerProject_fixed _ (p.kerProject_mem x)

/-- The same chosen rows are independent over any characteristic-zero
field, in particular over both the rationals and the reals. -/
theorem basis_field (K : Type) [Field K] [CharZero K] :
    LinearIndependent K (fun i j => (A (p.row i) j : K)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft K K p.col)
  apply Matrix.linearIndependent_rows_of_det_ne_zero
    (A := p.minor.map (fun z => (z : K)))
  rw [← Int.cast_det]
  exact Int.cast_ne_zero.mpr p.det_ne

theorem span_field (K : Type) [Field K] [CharZero K] :
    Submodule.span K (Set.range (fun i j => (A (p.row i) j : K))) =
      Submodule.span K (Set.range (fun i j => (A i j : K))) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨p.row i,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hD : (p.D : K) ≠ 0 := Nat.cast_ne_zero.mpr p.D_pos.ne'
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hD, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun t => (p.coeff (A i) t : K), ?_⟩
    funext j
    have h := congrArg (fun z : ℤ => (z : K)) (p.reconstruct_row i j).symm
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast] using h

theorem rank_field (K : Type) [Field K] [CharZero K] :
    finrank K (Submodule.span K (Set.range (fun i j => (A i j : K)))) = p.k := by
  rw [← p.span_field K, finrank_span_eq_card (p.basis_field K), Fintype.card_fin]

end Pivot

#print axioms Pivot.column_basis
#print axioms Pivot.column_span
#print axioms Pivot.kernel_basis
#print axioms Pivot.kernel_span
#print axioms Pivot.kernel_coords
#print axioms Pivot.kerProject_apply
#print axioms Pivot.kerProject_range
#print axioms Pivot.rank_field

end Cyclic.Short
