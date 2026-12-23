import OrdersArrayLiftClockReduction

/-! Three affine numerical shifts are compatible with the
same joint decoder even on boundary crossings. Only the
index shifts are evaluated at integer sites. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}
open Rebase (Low ClockTriple word visit)
variable {e N p L : ℕ} {H : Model e} {φ : Vec d → Vec e} {a b c : Vec d}
  {R : Sample m → Vec e → Vec d} {F : Vec d → ℂ}
variable {f : Sample m → ℝ}
variable {a' b' c' : Vec d}


def lowShift (p : ℕ) (i j : ℤ) : Low p := ![(i:ZMod p),(j:ZMod p)]

theorem visit_translate [NeZero N] [NeZero p] (h : ClockTriple N p G a b c)
    (v : ZMod N) (u : Low p) (l i j : ℤ) :
    G.EquivMod (visit G a b c (v+(l:ZMod N)) (u+lowShift p i j))
      (G.mul (realWord G a b c l i j) (visit G a b c v u)) := by
  have he := reduce_clocks h (v+(l:ZMod N)) (u+lowShift p i j)
    (l:=l+(v.val:ℤ)) (i:=i+((u 0).val:ℤ)) (j:=j+((u 1).val:ℤ))
    (by simp [add_comm]) (by simp [lowShift,add_comm]) (by simp [lowShift,add_comm])
  have hh := realWord_add h l i j v.val (u 0).val (u 1).val
  simp only [Int.cast_natCast,realWord_nat] at hh
  simp only [Int.cast_add,Int.cast_natCast,hh] at he
  exact he

theorem translated_decoder [NeZero N] [NeZero p] (h : ClockTriple N p G a b c)
    (hF : G.Invariant F) (v : ZMod N) (u : Low p) (l i j : ℤ) :
    F (visit G a b c (v+(l:ZMod N)) (u+lowShift p i j)) =
      F (G.mul (realWord G a b c l i j) (visit G a b c v u)) :=
  hF.eq (visit_translate h v u l i j)

#print axioms visit_translate
#print axioms translated_decoder

end Cyclic.Orders.Joint.ArrayLift
end
