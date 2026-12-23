import OrdersRadixCarrySize

/-! The additive cost of all digit and omission lifts costs
a fixed number of extra base powers at each coordinate. The cost
depends on the digit count and the number of omissions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
open ArrayLift (Whole)
variable {d n U : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {m : I → ℤ} {H D₀ W₀ : Vec d}
  {D W : I → Vec d} {E V : J → Vec d}
open ArrayLift (DyadicBound)
variable {A B : ℕ} {depth : Fin d → ℕ}


def carryRate (U l : ℕ) := 2 + ((U+2)+(1+2)) + 1 + (l+2) + 1

def carryDepth (U l b : ℕ) := b + carryRate U l + 1 + 2 + 1

theorem carry_cost_bound (hn : 1 ≤ n) {w : ℕ} (hw : w ≤ U*n^2) (l : ℕ) :
    DyadicBound n (carryRate U l) (carryCost n w l) := by
  have h₂ : DyadicBound n 2 2 := by simpa using DyadicBound.constant hn 2
  have hb : DyadicBound n 1 ((2:ℝ)^n) := ⟨by positivity,by rw [one_mul]⟩
  have hd := (DyadicBound.natural hn hw).mul (hb.mul h₂)
  exact (h₂.add hd hn).add ((DyadicBound.constant hn l).mul h₂) hn

theorem carry_depth (hn : 1 ≤ n) (hi : Fintype.card I ≤ U*n^2)
    (hm : ∀ i, (m i).natAbs ≤ 2^n)
    (h₀ : ∀ a, |W₀ a| ≤ 2) (hw : ∀ i a, |W i a| ≤ 2) (hv : ∀ j a, |V j a| ≤ 2)
    (hh : ∀ a, |H a| ≤ ((2:ℝ)^n)^(depth a)) (a : Fin d) :
    |rootCarry H m W₀ W V a| + 2 ≤ ((2:ℝ)^n)^(carryDepth U (Fintype.card J) (depth a)) := by
  have hx : DyadicBound n (depth a) |H a| := by
    refine ⟨abs_nonneg _,?_⟩
    rw [Nat.mul_comm (depth a) n,pow_mul]
    exact hh a
  have h₂ : DyadicBound n 2 2 := by simpa using DyadicBound.constant hn 2
  have hc := (hx.add (carry_cost_bound hn hi (Fintype.card J)) hn).add h₂ hn
  rw [← pow_mul,Nat.mul_comm n]
  exact (add_le_add (carry_bound H hm h₀ hw hv a) le_rfl).trans hc.2

#print axioms carry_cost_bound
#print axioms carry_depth

end Cyclic.Orders.Joint.Radix
end
