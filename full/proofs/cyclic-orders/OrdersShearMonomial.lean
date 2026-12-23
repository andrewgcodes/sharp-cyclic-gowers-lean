import OrdersShearConstant

/-! On a bounded box, a single shear costs at most its
parameter times the radius to the number of slots. A
translation changes only the base coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}


lemma piece_bound {u : Fin r → ℝ} (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (a : Option (Fin r)) :
    |piece u a none| ≤ B := by
  cases a with
  | none => simpa only [piece,abs_one] using hB
  | some i => exact (Nil.abs_coord_le u i).trans hu

theorem monomial_bound (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (a : Address k r) :
    |entry x a (origin k r)| ≤ B^k := by
  have hj (j) : ‖x j‖ ≤ B := (norm_le_pi_norm x j).trans hx
  rw [entry,Finset.abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => piece_bound hB (hj j) (a j))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]

lemma travel_bound (a : Fin k × Fin r) (s : ℝ) : ‖travel a s‖ ≤ |s| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,travel]
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

theorem atom_bound (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (a : Slot k r) (s : ℝ) :
    ‖(atom a s).base‖ ≤ |s| ∧
    |evaluate (atom a s).poly x| ≤ B^k * |s| := by
  have hb := zero_le_one.trans hB
  cases a with
  | inl u =>
    rw [travel_base,travel_poly,evaluate,shift_null,Pi.zero_apply,abs_zero]
    exact ⟨travel_bound u s,by positivity⟩
  | inr b =>
    rw [term_base,norm_zero,term_poly,evaluate,shift_term,abs_mul,mul_comm (B^k)]
    exact ⟨abs_nonneg _,mul_le_mul_of_nonneg_left (monomial_bound hB hx b.val) (abs_nonneg _)⟩

#print axioms piece_bound
#print axioms monomial_bound
#print axioms travel_bound
#print axioms atom_bound

end Cyclic.Orders.Joint.Shear
end
