import OrdersRadixClockGenerator

/-! Project the common orbit to each measured factor with no
increase in chain distance. This holds for every choice of slopes
and includes both endpoints of every distance comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Nil.Transfer (circle circle_heights)
open ArrayLift (Layer IntegerLaw SignedAxes IntForm)
variable {ι : Type} [Fintype ι] {d : ι → ℕ} {k N : ℕ}
variable (G : ∀ i, Model (d i)) (hk : 1 ≤ k)


variable [NeZero N]

theorem clock_read (g : ∀ i, Vec (d i)) (x : ZMod N) (i : ι) :
    Nil.Interleaved.read (clockFactors G hk)
      ((clockModel G hk).orbit (clockGenerator G hk N g) x) (some i) =
      (G i).orbit (g i) x :=
  clock_power G hk N g x.val (some i)

theorem clock_distance (g : ∀ i, Vec (d i)) (x y : ZMod N) (i : ι) :
    (G i).dist ((G i).orbit (g i) x) ((G i).orbit (g i) y) ≤
      (clockModel G hk).dist ((clockModel G hk).orbit (clockGenerator G hk N g) x)
        ((clockModel G hk).orbit (clockGenerator G hk N g) y) := by
  rw [← clock_read G hk g x i,← clock_read G hk g y i]
  exact Nil.Interleaved.distance (clockFactors G hk) _ _ (some i)

#print axioms clock_read
#print axioms clock_distance

end Cyclic.Orders.Joint.Radix
end
