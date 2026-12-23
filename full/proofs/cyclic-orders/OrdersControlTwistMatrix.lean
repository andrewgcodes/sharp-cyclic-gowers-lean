import OrdersDenomFrameDefs
import OrdersCoordAdjoint
import SharpGowersTwistAction
import SharpNetworkProjectionRank

/-!
# Integer alternating forms in a rational system of columns

The matrix acts on its second argument. Its rational kernel pulls back
along the rational retraction, costing at most the matrix rank. The
real kernel identities then hold on the entire subspace, including
irrational directions.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Cyclic.Sharp (Z)
open Cyclic.Sharp.Vertical Module Finset
open scoped Matrix
set_option autoImplicit false
variable {d m : ℕ} {G : Model d} {U : Submodule ℚ (VecQ d)}

abbrev Form (m : ℕ) := Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ

def matQ (M : Sharp.Twist.IMat m) : VecQ m →ₗ[ℚ] VecQ m :=
  (M.map (fun a => (a:ℚ))).mulVecLin

lemma mat_codim (M : Sharp.Twist.IMat m) :
    finrank ℚ (VecQ m ⧸ (matQ M).ker) = M.rank := by
  rw [(matQ M).quotKerEquivRange.finrank_eq]
  exact Sharp.Ext.rank_rat M

lemma mat_axis (M : Sharp.Twist.IMat m) (i j : Fin m) :
    extendQ (matQ M) (axis j 1) i = (M i j:ℝ) := by
  rw [← realQ_unit,extendQ_apply,matQ,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  simp [Sharp.Vertical.realQ,Matrix.col]

lemma mat_cast (M : Sharp.Twist.IMat m) (n : Z m) (i : Fin m) :
    extendQ (matQ M) (Sharp.Twist.castZ n) i = ((M *ᵥ n) i:ℝ) := by
  conv_lhs => rw [← unit_expansion (Sharp.Twist.castZ n)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mat_axis]
  simp [Sharp.Twist.castZ,Matrix.mulVec,dotProduct,mul_comm]

lemma form_sum (C : Form m) (x y : Vec m) :
    C x y = ∑ i, C (axis i 1) y * x i := by
  conv_lhs => rw [← unit_expansion x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

lemma form_cont (C : Form m) : Continuous (Function.uncurry (fun x y => C x y)) := by
  change Continuous (fun p : Vec m × Vec m => C p.1 p.2)
  conv => arg 1; ext p; rw [form_sum]
  exact continuous_finsetSum _ fun i _ =>
    (((C (axis i 1)).continuous_of_finiteDimensional).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst)

variable {M : Sharp.Twist.IMat m} {C : Form m}
  (hM : ∀ i j, (M i j:ℝ) = C (axis i 1) (axis j 1))

include hM in
lemma mat_row (x : Vec m) (i : Fin m) :
    extendQ (matQ M) x i = C (axis i 1) x := by
  rw [← unit_expansion x]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mat_axis,hM]

include hM in
theorem mat_dot (n : Z m) (x : Vec m) :
    Sharp.Twist.dot (M *ᵥ n) x = C x (Sharp.Twist.castZ n) := by
  rw [Sharp.Twist.dot,form_sum]
  exact sum_congr rfl fun i _ => by rw [← mat_row hM,mat_cast]

def cut (u : Columns G U m) (M : Sharp.Twist.IMat m) :
    Submodule ℚ (VecQ d) := U ⊓ (matQ M).ker.comap u.retract

lemma cut_le (u : Columns G U m) (M : Sharp.Twist.IMat m) : cut u M ≤ U := inf_le_left

theorem cut_codim (u : Columns G U m) (M : Sharp.Twist.IMat m) :
    finrank ℚ (VecQ d ⧸ cut u M) ≤ finrank ℚ (VecQ d ⧸ U) + M.rank :=
  (codim_inf_le _ _).trans (Nat.add_le_add_left
    ((codim_comap_le _ _).trans_eq (mat_codim M)) _)

lemma represent (u : Columns G U m) {x : Vec d} (hx : x ∈ realSpace U) :
    extendQ u.φ (extendQ u.retract x) = x := by
  rw [← u.range_real] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [u.retract_real]

include hM in
theorem cut_radical (u : Columns G U m) {x : Vec d} (hx : x ∈ realSpace (cut u M))
    (y : Vec m) : C y (extendQ u.retract x) = 0 := by
  rw [cut,realSpace_inf,realSpace_comap,realSpace_ker,Submodule.mem_inf,
    Submodule.mem_comap,LinearMap.mem_ker] at hx
  rw [form_sum]
  simp only [← mat_row hM,hx.2,Pi.zero_apply,zero_mul,sum_const_zero]

#print axioms mat_dot
#print axioms cut_codim
#print axioms cut_radical
end Cyclic.Orders.Nil.Slice
