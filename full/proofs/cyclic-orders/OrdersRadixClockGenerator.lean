import OrdersRadixClockLaws

/-! Choose all the generators in a single ordered product and
adjoin the original clock. The clock alone rules out every smaller
positive return, including when all the other components are constant. -/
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


def clockTuple (N : ℕ) (g : ∀ i, Vec (d i)) : ∀ j, Vec (clockWidth d j)
  | none => Nil.Clock.tick N
  | some i => g i

def clockGenerator (N : ℕ) (g : ∀ i, Vec (d i)) :=
  Nil.Interleaved.pack (clockFactors G hk) (clockTuple N g)

theorem clock_power (N : ℕ) (g : ∀ i, Vec (d i)) (q : ℕ) (j : Option ι) :
    Nil.Interleaved.read (clockFactors G hk)
      ((clockModel G hk).pow (clockGenerator G hk N g) q) j =
      (clockFactors G hk j).pow (clockTuple N g j) q := by
  refine ((Nil.Interleaved.projection (clockFactors G hk) j).pow
    (clockGenerator G hk N g) q).trans ?_
  exact congrArg (fun b => (clockFactors G hk j).pow b q)
    (Nil.Interleaved.read_pack (clockFactors G hk) (clockTuple N g) j)

theorem clock_linear [NeZero N] {g : ∀ i, Vec (d i)} (hg : ∀ i, (G i).Linear N (g i)) :
    (clockModel G hk).Linear N (clockGenerator G hk N g) := by
  apply (Nil.Interleaved.integral_iff (clockFactors G hk) _).mpr
  intro j
  rw [clock_power]
  cases j with
  | none => exact Nil.Clock.tick_linear (Nat.succ_le_succ hk)
  | some i => exact hg i

theorem clock_exact (N : ℕ) (g : ∀ i, Vec (d i)) (q : ℕ) (hq : 0 < q) (hq' : q < N) :
    ¬Nil.integral ((clockModel G hk).pow (clockGenerator G hk N g) q) := by
  intro h
  have he := (Nil.Interleaved.integral_iff (clockFactors G hk) _).mp h none
  rw [clock_power] at he
  exact Nil.Clock.tick_exact (Nat.succ_le_succ hk) q hq hq' he

#print axioms clock_power
#print axioms clock_linear
#print axioms clock_exact

end Cyclic.Orders.Joint.Radix
end
