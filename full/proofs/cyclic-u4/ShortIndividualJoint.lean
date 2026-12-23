import Short
import ShortIndividualCover

/-! §7.1. Kill precisely the span of differences of coordinate defects
over equal output defects. After projection the new joint defect is a
function of the output defect, and the output map factors through it. -/

noncomputable section

open Finset Matrix
open scoped Classical Pointwise

namespace Cyclic.Short.Individual
open Cube Counting
set_option autoImplicit false

variable {H V W : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [AddCommGroup W]
variable {d L : ℕ}

theorem defect_size_of_values (t : H → V) :
    len (defects t) ≤ len (values t)^3 := by
  have hs : defects t ⊆ (values t + values t) - values t := by
    apply image_subset_iff.mpr
    intro z _
    exact sub_mem_sub (add_mem_add (value_mem t z.1) (value_mem t z.2)) (value_mem t _)
  rw [pow_succ, sq]
  exact (len_mono hs).trans ((len_sub _ _).trans
    (mul_le_mul_of_nonneg_right (len_add _ _) (len_nonneg _)))

theorem values_doubling (b : H → W) :
    len (values b + values b) ≤ len (values b) * len (defects b) := by
  refine (len_mono ?_).trans (len_add _ _)
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨c,_,rfl⟩ := mem_image.mp hy
  refine mem_add.mpr ⟨_,value_mem b (a+c),_,defect_mem b a c,?_⟩
  unfold defect
  abel

theorem defect_size_mono (f : H → V) (b : H → W)
    (h : ∀ x y u v, defect f x y = defect f u v → defect b x y = defect b u v) :
    len (defects b) ≤ len (defects f) := by
  let F := fun p : H × H => defect f p.1 p.2
  let B := fun p : H × H => defect b p.1 p.2
  have hh : B.FactorsThrough F := fun p q => h p.1 p.2 q.1 q.2
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff B).mp hh
  refine (len_mono ?_).trans (len_image (defects f) g)
  apply image_subset_iff.mpr
  intro p _
  exact mem_image.mpr ⟨_,defect_mem f p.1 p.2,(congrFun hg p).symm⟩

/-- Differences of defects with the same image. -/
def rel (f : H → V) := {p : (H × H) × (H × H) //
  defect f p.1.1 p.1.2 = defect f p.2.1 p.2.2}

def diff (f : H → V) (z : H → Fin d → ℤ) (p : rel f) : Fin d → ℤ :=
  defect z p.1.1.1 p.1.1.2 - defect z p.1.2.1 p.1.2.2

omit [Fintype H] in
theorem defect_le (z : H → Fin d → ℤ) (hz : ∀ x j, (z x j).natAbs ≤ L)
    (x y : H) (j : Fin d) : ((defect z x y) j).natAbs ≤ L+L+L := by
  simp only [defect, Pi.sub_apply, Pi.add_apply]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz _ _) (hz _ _))) (hz _ _))

omit [Fintype H] in
theorem diff_le (f : H → V) (z : H → Fin d → ℤ) (hz : ∀ x j, (z x j).natAbs ≤ L)
    (p : rel f) (j : Fin d) : (diff f z p j).natAbs ≤ 6*L := by
  rw [show 6*L = (L+L+L)+(L+L+L) by omega]
  exact (Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (defect_le z hz _ _ _) (defect_le z hz _ _ _))

omit [Fintype H] in
theorem projected_defect (P : Matrix (Fin d) (Fin d) ℤ) (z : H → Fin d → ℤ) (x y : H) :
    defect (fun a => P *ᵥ z a) x y = P *ᵥ defect z x y := by
  rw [defect,defect,Matrix.mulVec_sub,Matrix.mulVec_add]

theorem project_size (f : H → V) (z : H → Fin d → ℤ) (P : Matrix (Fin d) (Fin d) ℤ)
    (h : ∀ p, P *ᵥ diff f z p = 0) :
    len (defects (fun a => P *ᵥ z a)) ≤ len (defects f) := by
  apply defect_size_mono
  intro x y u v he
  rw [projected_defect,projected_defect,← sub_eq_zero,← Matrix.mulVec_sub]
  exact h ⟨((x,y),(u,v)),he⟩

variable [Module ℚ V]

theorem evaluate_int (U : Fin d → V) (z : Fin d → ℤ) :
    Fintype.linearCombination ℚ U (rat z) = ∑ j, z j • U j := by
  simp only [Fintype.linearCombination_apply, rat, Int.cast_smul_eq_zsmul]

theorem expand_int (Z : (Fin d → ℚ) →ₗ[ℚ] V) (z : Fin d → ℤ) :
    Z (rat z) = ∑ j, z j • Z (Pi.single j 1) := by
  have hv : rat z = ∑ j, (z j : ℚ) • (Pi.single j (1 : ℚ) : Fin d → ℚ) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
    rfl
  rw [hv, map_sum]
  simp only [Int.cast_smul_eq_zsmul, map_zsmul]

theorem rat_mul (P : Matrix (Fin d) (Fin d) ℤ) (z : Fin d → ℤ) :
    rat (P *ᵥ z) = (P.map (fun a => (a : ℚ))).mulVecLin (rat z) := by
  ext i
  simp [rat, Matrix.mulVec_apply, dotProduct]

omit [Fintype H] in
theorem diff_killed (f : H → V) (z : H → Fin d → ℤ) (Z : (Fin d → ℚ) →ₗ[ℚ] V)
    (he : ∀ x, Z (rat (z x)) = f x) (p : rel f) : Z (rat (diff f z p)) = 0 := by
  have eq (x y : Fin d → ℤ) : rat (x - y) = rat x - rat y := by ext; simp [rat]
  have ea (x y : Fin d → ℤ) : rat (x + y) = rat x + rat y := by ext; simp [rat]
  rw [diff, eq, map_sub, sub_eq_zero]
  simp only [defect, eq, ea, map_sub, map_add, he]
  exact p.2

/-- The joint defect set can be made no bigger than the output defect
set, with an explicit coefficient bound and no increase in dimension. -/
theorem refine_coordinates (f : H → V) (U : Fin d → V) (z : H → Fin d → ℤ)
    (hz : ∀ x j, (z x j).natAbs ≤ L) (he : ∀ x, f x = ∑ j, z x j • U j) :
    ∃ (U' : Fin d → V) (b : H → Fin d → ℤ),
      (∀ x j, (b x j).natAbs ≤ d * (bound d (6*L) * L)) ∧
      len (defects b) ≤ len (defects f) ∧ ∀ x, f x = ∑ j, b x j • U' j := by
  obtain ⟨p⟩ := exists_pivot (diff f z) (diff_le f z hz)
  let Z := Fintype.linearCombination ℚ U
  have hZ (x) : Z (rat (z x)) = f x := (evaluate_int U _).trans (he x).symm
  obtain ⟨Z',hZ'⟩ := p.factor Z (diff_killed f z Z hZ)
  refine ⟨fun j => Z' (Pi.single j 1),fun x => p.proj *ᵥ z x,fun x => p.proj_vec_le _ (hz x),
    project_size f z p.proj p.proj_kills,?_⟩
  intro x
  rw [← expand_int, rat_mul, ← hZ, hZ']
  rfl

#print axioms values_doubling
#print axioms project_size
#print axioms refine_coordinates

end Cyclic.Short.Individual
end
