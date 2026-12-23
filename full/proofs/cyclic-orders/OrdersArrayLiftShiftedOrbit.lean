import OrdersArrayLiftPowerReturn

/-! Add a numerical integer shift first and reduce the
live orbit afterwards. The resulting element represents the
translated point even when the shift crosses several periods. -/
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


theorem shifted_orbit [NeZero N] (h : G.Linear N a) (v : ZMod N) (l : ℤ) :
    G.EquivMod (G.orbit a (v+(l:ZMod N))) (G.mul (G.powerReal a (l:ℝ)) (G.orbit a v)) := by
  have hh := power_coset h (v:=v+(l:ZMod N)) (l:=l+(v.val:ℤ)) (by simp [add_comm])
  rwa [Int.cast_add,Int.cast_natCast,G.powerReal_add,G.powerReal_nat] at hh

theorem shifted_left [NeZero N] (h : G.Linear N a) (v : ZMod N) (l : ℤ) (x : Vec d) :
    G.EquivMod (G.mul x (G.orbit a (v+(l:ZMod N))))
      (G.mul x (G.mul (G.powerReal a (l:ℝ)) (G.orbit a v))) :=
  (shifted_orbit h v l).mul_left x

theorem shifted_read [NeZero N] (h : G.Linear N a) (hF : G.Invariant F)
    (v : ZMod N) (l : ℤ) (x : Vec d) :
    F (G.mul x (G.orbit a (v+(l:ZMod N)))) =
      F (G.mul x (G.mul (G.powerReal a (l:ℝ)) (G.orbit a v))) :=
  hF.eq (shifted_left h v l x)

#print axioms shifted_orbit
#print axioms shifted_left
#print axioms shifted_read

end Cyclic.Orders.Joint.ArrayLift
end
