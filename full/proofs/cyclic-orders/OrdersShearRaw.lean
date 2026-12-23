import OrdersShearShiftWeight

/-! The transported multiplication has an integral
weighted formula. Its mixed correction gives the law
needed to pass to an ordered model. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open ArrayLift (IntForm)
variable {d l : ℕ} {w : Fin d → ℕ} {f g : Vec d → Vec d → ℝ}


theorem join_slot (a : Slot k r) :
    Formula (grade k r) (weight a) (fun x y => join k r x y (key a)) := by
  have hf := Formula.fst (w:=grade k r) (key a)
  have hg := Formula.snd (w:=grade k r) (key a)
  rw [grade_key] at hf hg
  simp only [join,pack_key]
  cases a with
  | inl u =>
    simp only [read,base_mul,Pi.add_apply,base_read]
    exact hf.add hg
  | inr b =>
    simp only [read,poly_mul,Pi.add_apply,poly_read]
    exact hg.add (shifted_formula b.val)

theorem join_formula (a : Fin (dim k r)) :
    Formula (grade k r) (grade k r a) (fun x y => join k r x y a) := by
  simpa only [grade,key,Equiv.symm_apply_apply] using join_slot (order k r a)

lemma unpack_zero (k r : ℕ) : (pack k r).symm 0 = 1 := by
  apply read_ext
  intro a
  rw [unpack_key]
  cases a <;> rfl

lemma join_zero (x : Vec (dim k r)) : join k r x 0 = x := by
  rw [join,unpack_zero,mul_one,Equiv.apply_symm_apply]

lemma zero_join (x : Vec (dim k r)) : join k r 0 x = x := by
  rw [join,unpack_zero,one_mul,Equiv.apply_symm_apply]

theorem join_law (a : Fin (dim k r)) :
    Nil.Cross (grade k r) (grade k r a) (fun x y => join k r x y a - (x a + y a)) := by
  simpa only [join_zero,zero_join,Pi.zero_apply,add_zero] using (join_formula a).1.mixed

def raw (k r : ℕ) : Nil.Raw (dim k r) where
  step := k
  w := grade k r
  positive := grade_pos
  degree := grade_bound
  sorted := grade_sorted k r
  mul := join k r
  assoc := join_assoc k r
  axis_add := join_axis k r
  law := join_law
  mul_integral := join_integral k r

#print axioms join_slot
#print axioms join_formula
#print axioms unpack_zero
#print axioms join_zero
#print axioms zero_join
#print axioms join_law
#print axioms raw

end Cyclic.Orders.Joint.Shear
end
