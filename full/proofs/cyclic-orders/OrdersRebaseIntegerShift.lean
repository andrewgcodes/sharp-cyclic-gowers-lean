import OrdersRebaseLow

/-! An additive lift modulo the lattice respects every
integer shift. The low digit section is used only at its
actual integer values and need not be additive. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open NearFour.Exact (center center_bound center_congruent)
variable {p N : ℕ}
variable {U : ZMod N → Vec r}


theorem integer_grid (hU : AffineLift U) (m : ℤ) : integral (m • U 1 - U m) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : ℕ, m = (a:ℤ)-b := ⟨m.toNat,(-m).toNat,by omega⟩
  intro i
  obtain ⟨d,hd⟩ := Flag.Recover.multiple hU i a
  obtain ⟨e,he⟩ := Flag.Recover.multiple hU i b
  obtain ⟨k,hk⟩ := hU ((a:ZMod N)-b) b i
  rw [Pi.sub_apply,Pi.add_apply,sub_add_cancel] at hk
  refine ⟨d-e-k,?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul]
  push_cast
  linear_combination hd - he - hk

theorem integer_shift (hU : AffineLift U) (x : ZMod N) (m : ℤ) :
    integral (U x + m • U 1 - U (x+m)) := by
  have h := add_integer (hU x (m:ZMod N)) (integer_grid hU m)
  convert h using 1
  abel

def shift (z : Low p) : ℤ := digit (z 0) + p * digit (z 1)

def index (t : JointTime N p) : ZMod N := t.1 + shift t.2

lemma shift_zero : shift (0 : Low p) = 0 := by
  simp [shift,digit_zero]

lemma index_base (x : ZMod N) : index (x,(0 : Low p)) = x := by
  simp [index,shift_zero]

#print axioms integer_grid
#print axioms integer_shift
#print axioms shift_zero
#print axioms index_base

end Cyclic.Orders.Joint.Rebase
end
