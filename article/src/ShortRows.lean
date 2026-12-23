import ShortRational

/-! Coordinates in actual witness rows, and their transport to unrestricted
target lists. The coefficient bounds are entirely on the source side. -/

namespace Cyclic.Short

open Matrix Module
variable {ι V : Type} {d k B L n : ℕ} {A : ι → Fin d → ℤ}

namespace Pivot

variable (p : Pivot A B)

/-- Vector form of the integer reconstruction formula. -/
theorem reconstruct_vec (x : Fin d → ℤ)
    (hx : rat x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i)))) :
    (p.D : ℚ) • rat x = ∑ i, (p.coeff x i : ℚ) • rat (A (p.row i)) := by
  funext j
  have h := congrArg (fun z : ℤ => (z : ℚ)) (p.reconstruct x hx j)
  simpa only [rat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum] using h

/-- Source coordinates may be transported through an arbitrary linear map. -/
theorem reconstruct_map [AddCommGroup V] [Module ℚ V] (Z : (Fin d → ℚ) →ₗ[ℚ] V)
    (x : Fin d → ℤ) (hx : rat x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i)))) :
    (p.D : ℚ) • Z (rat x) = ∑ i, (p.coeff x i : ℚ) • Z (rat (A (p.row i))) := by
  simpa only [map_smul, map_sum] using congrArg Z (p.reconstruct_vec x hx)

/-- The list version uses only an additive group and integer scalars. -/
theorem reconstruct_list [AddCommGroup V] (U : Fin d → V) (x : Fin d → ℤ)
    (hx : rat x ∈ Submodule.span ℚ (Set.range (fun i => rat (A i)))) :
    p.D • (∑ j, x j • U j) = ∑ i, p.coeff x i • (∑ j, A (p.row i) j • U j) := by
  rw [← natCast_zsmul]
  simp only [Finset.smul_sum, ← mul_smul, p.reconstruct x hx, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- The linear map interpolating any output labels at the chosen rows. -/
def interpolate [AddCommGroup V] [Module ℚ V] (y : ι → V) : (Fin d → ℚ) →ₗ[ℚ] V :=
  (p.D : ℚ)⁻¹ • (Fintype.linearCombination ℚ (y ∘ p.row)).comp
    (p.C.map (fun z => (z : ℚ))).vecMulLinear

theorem interpolate_apply [AddCommGroup V] [Module ℚ V] (y : ι → V) (x : Fin d → ℤ) :
    p.interpolate y (rat x) = ∑ i, ((p.coeff x i : ℚ) / p.D) • y (p.row i) := by
  rw [interpolate, LinearMap.smul_apply, LinearMap.comp_apply, Fintype.linearCombination_apply,
    Matrix.vecMulLinear_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, div_eq_inv_mul, coeff_apply, Int.cast_sum]
  simp only [Int.cast_mul]
  rfl

theorem interpolate_basis [AddCommGroup V] [Module ℚ V] (y : ι → V) (i : Fin p.k) :
    p.interpolate y (rat (A (p.row i))) = y (p.row i) := by
  have h (t : Fin p.k) : p.coeff (A (p.row i)) t = if i = t then (p.D : ℤ) else 0 := by
    change (p.R * p.C) i t = _
    rw [p.R_mul_C, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    simp
  simp [p.interpolate_apply, h, ite_div, ite_smul, p.D_ne]

theorem interpolate_column [AddCommGroup V] [Module ℚ V] (y : ι → V) (j : Fin d) :
    p.interpolate y (Pi.single j 1) = ∑ i, ((p.C j i : ℚ) / p.D) • y (p.row i) := by
  rw [interpolate, LinearMap.smul_apply, LinearMap.comp_apply, Fintype.linearCombination_apply,
    Matrix.vecMulLinear_apply, Finset.smul_sum]
  simp [Matrix.vecMul_apply, smul_smul, div_eq_inv_mul]

end Pivot

/-- Rational rows are cleared separately before selecting witnesses. The
denominator in the decomposition is always the fixed D times the input q. -/
theorem rational_minor (v : ι → Fin d → ℚ) (hv : ∀ i, SmallVec B (v i)) :
    ∃ k ≤ d, ∃ (r : Fin k ↪ ι) (D : ℕ), 0 < D ∧ D ≤ bound d B ∧
      LinearIndependent ℚ (v ∘ r) ∧
      Submodule.span ℚ (Set.range (v ∘ r)) = Submodule.span ℚ (Set.range v) ∧
      ∀ (x : Fin d → ℚ) (q : ℕ) (z : Fin d → ℤ), (q : ℚ) • x = rat z →
        (∀ j, (z j).natAbs ≤ B) → x ∈ Submodule.span ℚ (Set.range v) →
        ∃ a : Fin k → ℤ, (∀ i, (a i).natAbs ≤ B * bound d B) ∧
          ((q * D : ℕ) : ℚ) • x = ∑ i, (a i : ℚ) • v (r i) := by
  unfold SmallVec at hv
  choose m w hm hml hw he using hv
  obtain ⟨p⟩ := exists_pivot w hw
  have hspan := span_rescale v w m hm he
  have hr : Submodule.span ℚ (Set.range (v ∘ p.row)) = Submodule.span ℚ (Set.range v) := by
    rw [← span_rescale (v ∘ p.row) (w ∘ p.row) (m ∘ p.row) (fun i => hm _) (fun i => he _)]
    exact p.span.trans hspan
  refine ⟨p.k,p.le,p.row,p.D,p.D_pos,p.D_le.trans height_le_bound,?_,hr,?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hr, Fintype.card_fin, ← hspan]
    exact p.rank_eq
  intro x q z hq hz hx
  have hmem : rat z ∈ Submodule.span ℚ (Set.range (fun i => rat (w i))) := by
    rw [hspan, ← hq]
    exact Submodule.smul_mem _ _ hx
  refine ⟨fun i => (m (p.row i) : ℤ) * p.coeff z i, ?_, ?_⟩
  · intro i
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hml _) (p.coeff_le z hz i)
  · rw [Nat.cast_mul, mul_comm, mul_smul, hq, p.reconstruct_vec z hmem]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul, Int.cast_natCast, mul_comm, mul_smul, he]

theorem short_basis (v : ι → Fin d → ℚ) (hv : ∀ i, SmallVec B (v i)) :
    ∃ k ≤ d, ∃ r : Fin k ↪ ι, LinearIndependent ℚ (v ∘ r) ∧
      Submodule.span ℚ (Set.range (v ∘ r)) = Submodule.span ℚ (Set.range v) ∧
      ∀ x ∈ Submodule.span ℚ (Set.range v), SmallVec B x →
        ∃ c : Fin k → ℚ, SmallVec (B * bound d B) c ∧ ∑ i, c i • v (r i) = x := by
  obtain ⟨k,hk,r,D,hD,hD',hi,hs,h⟩ := rational_minor v hv
  refine ⟨k,hk,r,hi,hs,?_⟩
  rintro x hx ⟨q,z,hq,hq',hz,he⟩
  obtain ⟨a,ha,ha'⟩ := h x q z he hz hx
  have hn : ((q * D : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hq hD).ne'
  refine ⟨((q * D : ℕ) : ℚ)⁻¹ • rat a,
    ⟨q*D,a,Nat.mul_pos hq hD,Nat.mul_le_mul hq' hD',ha,smul_inv_smul₀ hn _⟩,?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, rat, mul_smul, ← Finset.smul_sum]
  rw [← ha', inv_smul_smul₀ hn]

theorem basis_bound (hn : 2 ≤ n) (hd : d ≤ n) (hB : B ≤ 2^n) :
    B * bound d B ≤ 2^(n^6) := by
  refine (Nat.mul_le_mul hB (bound_le hn hd hB)).trans ?_
  rw [← pow_add, pow_succ n 5]
  apply Nat.pow_le_pow_right (by decide)
  have h5 : n ≤ n^5 := Nat.le_self_pow (by decide) _
  exact (Nat.add_le_add_right h5 _).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hn)

theorem short_basis_bits (v : ι → Fin d → ℚ) (hn : 2 ≤ n) (hd : d ≤ n)
    (hv : ∀ i, SmallVec (2^n) (v i)) :
    ∃ k ≤ d, ∃ r : Fin k ↪ ι, LinearIndependent ℚ (v ∘ r) ∧
      Submodule.span ℚ (Set.range (v ∘ r)) = Submodule.span ℚ (Set.range v) ∧
      ∀ x ∈ Submodule.span ℚ (Set.range v), SmallVec (2^n) x →
        ∃ c : Fin k → ℚ, SmallVec (2^(n^6)) c ∧ ∑ i, c i • v (r i) = x := by
  obtain ⟨k,hk,r,hi,hs,h⟩ := short_basis v hv
  refine ⟨k,hk,r,hi,hs,fun x hx hsmall => ?_⟩
  obtain ⟨c,hc,he⟩ := h x hx hsmall
  exact ⟨c,hc.mono (basis_bound hn hd le_rfl),he⟩

#print axioms Pivot.reconstruct_map
#print axioms Pivot.reconstruct_list
#print axioms Pivot.interpolate_basis
#print axioms Pivot.interpolate_column
#print axioms rational_minor
#print axioms short_basis
#print axioms short_basis_bits

end Cyclic.Short
