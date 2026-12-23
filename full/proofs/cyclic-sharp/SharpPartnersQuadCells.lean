import SharpPartnersQuadLimit
import SharpPartnersMeasureDefs

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace Cyclic.Sharp.Euclid
set_option autoImplicit false
namespace QuadratureProof
open scoped Pointwise
variable {d n R m : ℕ} {p : E d → ℝ}


def grid (m : ℕ) (x : E d) : Z d := fun i => ⌊x i * (m:ℝ)⌋

lemma cell (hm : 0 < m) (i : Z d) :
    MeasurableSet {x | grid m x = i} ∧
    volume {x | grid m x = i} = ENNReal.ofReal (1/(m:ℝ)^d) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let a := fun j => (i j:ℝ)/(m:ℝ)
  let b := fun j => ((i j:ℝ)+1)/(m:ℝ)
  have h : {x | grid m x = i} = Set.univ.pi (fun j => Set.Ico (a j) (b j)) := by
    ext x
    simp only [Set.mem_ofPred_eq,grid,funext_iff,Set.mem_pi,Set.mem_univ,forall_const,
      Set.mem_Ico,Int.floor_eq_iff,a,b,div_le_iff₀ hp,lt_div_iff₀ hp]
  rw [h]
  refine ⟨(measurableSet_pi (Set.countable_univ)).mpr (Or.inl fun _ _ =>
    measurableSet_Ico),?_⟩
  have he (j) : b j-a j = 1/(m:ℝ) := by
    unfold b a
    rw [← sub_div,add_sub_cancel_left]
  simp only [Real.volume_pi_Ico,he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 1/m),div_pow,one_pow]

lemma dist_mesh (hm : 0 < m) (x : E d) : dist (mesh m (grid m x)) x ≤ (1:ℝ)/m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have h := (div_le_iff₀ hp).mpr (Int.floor_le (x i * (m:ℝ)))
  have h' := (lt_div_iff₀ hp).mpr (Int.lt_floor_add_one (x i * (m:ℝ)))
  rw [add_div] at h'
  rw [Real.dist_eq,mesh,grid,abs_le]
  constructor <;> linarith only [h,h',show 0 ≤ 1/(m:ℝ) by positivity]

lemma tile_mem (hm : 0 < m) {i : Z d} (hi : ‖mesh m i‖ ≤ R) : i ∈ tile d R m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have h (j : Fin d) : -((R*m:ℕ):ℤ) ≤ i j ∧ i j ≤ ((R*m:ℕ):ℤ) := by
    have ht := (norm_le_pi_norm _ j).trans hi
    rw [mesh,Real.norm_eq_abs,abs_le,le_div_iff₀ hp,div_le_iff₀ hp,neg_mul] at ht
    exact_mod_cast ht
  exact Finset.mem_Icc.mpr ⟨fun j => (h j).1,fun j => (h j).2⟩

def cubeGrid (m : ℕ) (z : Three (E d)) : Three (Z d) :=
  (grid m z.1,grid m z.2.1,grid m z.2.2)

def cubeMesh (m : ℕ) (i : Three (Z d)) : Three (E d) :=
  (mesh m i.1,mesh m i.2.1,mesh m i.2.2)

lemma cubeCell (hm : 0 < m) (i : Three (Z d)) :
    MeasurableSet {x | cubeGrid m x = i} ∧
    volume {x | cubeGrid m x = i} = ENNReal.ofReal (1/((m:ℝ)^d)^3) := by
  have he : {x | cubeGrid m x = i} = {x | grid m x = i.1} ×ˢ
      {x | grid m x = i.2.1} ×ˢ {x | grid m x = i.2.2} := by
    ext x
    rcases i with ⟨i,j,k⟩
    simp [cubeGrid]
  rw [he]
  refine ⟨(cell hm _).1.prod ((cell hm _).1.prod (cell hm _).1),?_⟩
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod (E d) (E d),
    Measure.prod_prod,(cell hm _).2,(cell hm _).2,(cell hm _).2]
  rw [← mul_assoc,← sq,← pow_succ,← ENNReal.ofReal_pow (by positivity),div_pow,one_pow]

lemma dist_cubeMesh (hm : 0 < m) (x : Three (E d)) :
    dist (cubeMesh m (cubeGrid m x)) x ≤ (1:ℝ)/m := by
  rw [Prod.dist_eq,Prod.dist_eq]
  exact max_le (dist_mesh hm _) (max_le (dist_mesh hm _) (dist_mesh hm _))

#print axioms cell
#print axioms cubeCell
end QuadratureProof

end Cyclic.Sharp.Euclid
end
