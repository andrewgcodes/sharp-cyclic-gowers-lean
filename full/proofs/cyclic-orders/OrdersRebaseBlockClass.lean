import OrdersRebaseBlockClock

/-! On a complete translated block an affine class
has one real slope against the normalized clock. Undoing
the denominator is exact before the reduction of slopes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Gowers
variable {N : ℕ} [NeZero N]
open NearFour (blockIndex)
variable {p : ℕ}


def blockRows (N : ℕ) (v : Vec r) : Fin r → Vec 1 :=
  fun i _ => (N:ℝ)*v i

theorem block_rows (v : Vec r) (x : ZMod N) :
    rows (blockRows N v) (singleTime x) = x.val • v := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  funext i
  rw [rows_apply,Placement.row,Fin.sum_univ_one,Pi.smul_apply,nsmul_eq_mul]
  unfold blockRows singleTime time
  field_simp

theorem block_class {F : ZMod p → Vec r} (hF : Shear.AffineClass F)
    (t : ZMod N) (q : ℕ) :
    ∃ (a : Vec r) (R : Fin r → Vec 1),
      ∀ x, integral (a + rows R (clocks t x) - F (blockIndex p t q x)) := by
  obtain ⟨a,v,hv⟩ := hF
  refine ⟨a + (N*q) • v,blockRows N v,?_⟩
  intro x
  have he := hv ((x-t).val + N*q)
  rw [add_smul] at he
  rw [clocks,block_rows,add_assoc,add_comm ((N*q) • v)]
  exact he

theorem raised_block {F : ZMod p → Vec r} (hF : Shear.AffineClass F)
    (t : ZMod N) (q : ℕ) :
    ∃ (a : Vec r) (R : Fin r → Vec 1),
      AffineLift (raised R a (bias t) (F ∘ blockIndex p t q) (clocks t)) := by
  obtain ⟨a,R,h⟩ := block_class hF t q
  have h₀ : AffineLift (fun _ : ZMod N => (0:Vec r)) := by
    intro x y
    simp
  refine ⟨a,R,augmented_affine h₀ (clocks_affine t) ?_⟩
  intro x
  simpa only [add_zero,Function.comp_apply] using h x

#print axioms block_rows
#print axioms block_class
#print axioms raised_block

end Cyclic.Orders.Joint.Rebase
end
