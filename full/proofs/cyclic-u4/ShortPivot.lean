import ShortBasic

/-! A single signed adjugate works for the whole span. The sparse matrix C
has d rows and k columns; it is used on the right for row coordinates,
and on the left for the section of the original system. -/

namespace Cyclic.Short

open Matrix
variable {ι : Type} {d B L n : ℕ} {A : ι → Fin d → ℤ}

namespace Pivot

variable (p : Pivot A B)

def minor : Matrix (Fin p.k) (Fin p.k) ℤ :=
  Matrix.of (fun i j => A (p.row i) (p.col j))

def D : ℕ := p.minor.det.natAbs

def adj : Matrix (Fin p.k) (Fin p.k) ℤ := p.minor.det.sign • p.minor.adjugate

def R : Matrix (Fin p.k) (Fin d) ℤ := Matrix.of (fun i => A (p.row i))

def C : Matrix (Fin d) (Fin p.k) ℤ :=
  Matrix.of fun j i => ∑ t, if p.col t = j then p.adj t i else 0

def coeff (x : Fin d → ℤ) : Fin p.k → ℤ := x ᵥ* p.C

theorem D_pos : 0 < p.D := Int.natAbs_pos.mpr p.det_ne

theorem D_zero_rank (h : p.k = 0) : p.D = 1 := by
  have : IsEmpty (Fin p.k) := by rw [h]; infer_instance
  simp [D]

theorem D_le : p.D ≤ height d B := by
  apply le_trans _ (height_mono p.le)
  exact det_bound p.minor fun _ _ => (p.entries _ _).trans (Nat.le_succ _)

theorem adj_le (i j : Fin p.k) : (p.adj i j).natAbs ≤ height d B := by
  rw [adj, Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign,
    if_neg (show p.minor.det ≠ 0 from p.det_ne), one_mul]
  exact (adjugate_bound p.minor (fun _ _ => p.entries _ _) i j).trans (height_mono p.le)

theorem minor_mul_adj : p.minor * p.adj = (p.D : ℤ) • (1 : Matrix (Fin p.k) (Fin p.k) ℤ) := by
  rw [adj, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, Int.sign_mul_self]; rfl

theorem adj_mul_minor : p.adj * p.minor = (p.D : ℤ) • (1 : Matrix (Fin p.k) (Fin p.k) ℤ) := by
  rw [adj, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, Int.sign_mul_self]; rfl

theorem C_col (t i : Fin p.k) : p.C (p.col t) i = p.adj t i := by
  simp [C, p.col.injective.eq_iff]

theorem C_off {j : Fin d} (hj : j ∉ Set.range p.col) (i : Fin p.k) : p.C j i = 0 := by
  simp [C, show ∀ t, p.col t ≠ j from fun t ht => hj ⟨t,ht⟩]

theorem C_le (j : Fin d) (i : Fin p.k) : (p.C j i).natAbs ≤ height d B := by
  by_cases hj : j ∈ Set.range p.col
  · obtain ⟨t, rfl⟩ := hj
    rw [p.C_col]
    exact p.adj_le _ _
  · simp [p.C_off hj]

theorem coeff_apply (x : Fin d → ℤ) (i : Fin p.k) :
    p.coeff x i = ∑ j, x j * p.C j i := rfl

theorem coeff_cols (x : Fin d → ℤ) (i : Fin p.k) :
    p.coeff x i = ∑ t, x (p.col t) * p.adj t i := by
  simp only [coeff_apply, C, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

theorem R_mul_C : p.R * p.C = (p.D : ℤ) • (1 : Matrix (Fin p.k) (Fin p.k) ℤ) := by
  rw [← p.minor_mul_adj]
  ext i j
  exact p.coeff_cols (A (p.row i)) j

theorem coeff_le_of (x : Fin d → ℤ) (hx : ∀ j, (x j).natAbs ≤ L) (i : Fin p.k) :
    (p.coeff x i).natAbs ≤ d * (L * height d B) := by
  rw [p.coeff_apply]
  apply sum_bound
  intro j
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (hx _) (p.C_le _ _)

theorem coeff_le (x : Fin d → ℤ) (hx : ∀ j, (x j).natAbs ≤ B) (i : Fin p.k) :
    (p.coeff x i).natAbs ≤ bound d B := by
  refine (p.coeff_le_of x hx i).trans ?_
  rw [bound, ← mul_assoc, add_mul, one_mul]
  omega

/-- If the rows of R span x, applying C recovers its coordinates scaled by D. -/
theorem reconstruct_rat (x : Fin d → ℚ)
    (hx : x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i)))) :
    (x ᵥ* (p.C.map (fun z => (z : ℚ)))) ᵥ* (p.R.map (fun z => (z : ℚ))) = (p.D : ℚ) • x := by
  rw [← p.span, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨a, ha⟩ := hx
  have hax : a ᵥ* (p.R.map (fun z => (z : ℚ))) = x := by
    rw [← ha]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hRC : p.R.map (fun z => (z : ℚ)) * p.C.map (fun z => (z : ℚ)) =
      (p.D : ℚ) • (1 : Matrix (Fin p.k) (Fin p.k) ℚ) := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin p.k) (Fin p.k) ℤ => (M i j : ℚ)) p.R_mul_C
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite Int.cast,
      Int.cast_one, Int.cast_zero] using h
  rw [← hax, Matrix.vecMul_vecMul a, hRC, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.smul_vecMul]

theorem reconstruct (x : Fin d → ℤ)
    (hx : rat x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i)))) (j : Fin d) :
    (p.D : ℤ) * x j = ∑ i, p.coeff x i * A (p.row i) j := by
  apply Int.cast_injective (α := ℚ)
  have h := congrFun (p.reconstruct_rat (rat x) hx).symm j
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, coeff_apply]
  exact h

theorem reconstruct_row (u : ι) (j : Fin d) :
    (p.D : ℤ) * A u j = ∑ i, p.coeff (A u) i * A (p.row i) j :=
  p.reconstruct _ (Submodule.subset_span (Set.mem_range_self u)) j

end Pivot

/-- All bounded integral vectors in the rational span use a single common
denominator. No finiteness or nonemptiness of the set S is needed. -/
theorem common_minor (S : Set (Fin d → ℤ)) (hn : 2 ≤ n) (hd : d ≤ n)
    (hS : ∀ x ∈ S, ∀ j, (x j).natAbs ≤ 2^n) :
    ∃ k ≤ d, ∃ (g : Fin k → Fin d → ℤ) (D : ℕ),
      (∀ i, g i ∈ S) ∧ 0 < D ∧ D ≤ 2^(n^5) ∧
      ∀ c : Fin d → ℤ, (∀ j, (c j).natAbs ≤ 2^n) →
        (fun i => (c i : ℚ)) ∈ Submodule.span ℚ ((fun u i => (u i : ℚ)) '' S) →
        ∃ a : Fin k → ℤ, (∀ i, (a i).natAbs ≤ 2^(n^5)) ∧
          ∀ j, (D : ℤ) * c j = ∑ i, a i * g i j := by
  obtain ⟨p⟩ := exists_pivot (fun x : S => x.1) (fun x => hS x x.2)
  have hb := bound_le hn hd (le_refl (2^n))
  refine ⟨p.k, p.le, fun i => (p.row i).1, p.D, fun i => (p.row i).2, p.D_pos,
    p.D_le.trans (height_le_bound.trans hb), ?_⟩
  intro c hc h
  rw [Set.image_eq_range] at h
  exact ⟨p.coeff c, fun i => (p.coeff_le c hc i).trans hb, p.reconstruct c h⟩

#print axioms Pivot.R_mul_C
#print axioms Pivot.reconstruct_rat
#print axioms Pivot.reconstruct
#print axioms common_minor

end Cyclic.Short
