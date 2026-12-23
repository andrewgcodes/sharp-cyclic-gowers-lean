import OrdersWalkBoundRecord

/-! Linear bit cost for the radius and a quadratic
bound for the number of generators. -/
noncomputable section
namespace Cyclic.Orders.Joint.Walks
open Finset Balls
open NearFour.Metric.Record (margin margin_eq mulBase budget)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {j u m n l s d t e : ℕ}



def factor₀ := (4*mulBase 1)^2
def radius₀ := 4 + 4*(4*mulBase 1) + budget 1

lemma width_bound (hx : (2^u)^2 ≤ 4*(mulBase 1*n)) :
    width u ≤ factor₀*n^2 := by
  calc
    width u = ((2^u)^2)^2 := by unfold width;rw [← pow_mul ((2:ℕ)^u) 2 2]
    _ ≤ (4*(mulBase 1*n))^2 := Nat.pow_le_pow_left hx _
    _ = _ := by unfold factor₀;ring

lemma radius_bound (hn : 1 ≤ n) (hx : (2^u)^2 ≤ 4*(mulBase 1*n)) :
    let t := expansion^(16*u)
    (width u*t+width u*t+t)*(n+n) ≤ 2^(radius₀*n) := by
  intro t
  have h₁ : t ≤ 2^(budget 1*n) := (Nat.le_add_right t t).trans
    (NearFour.Metric.Record.radius_budget le_rfl hx)
  have h₂ : width u ≤ 2^(4*(4*mulBase 1)*n) := by
    have hu := (Nat.lt_two_pow_self (n:=u)).le.trans
      ((le_self_pow₀ Nat.one_le_two_pow (by decide : 2 ≠ 0)).trans hx)
    rw [width,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by rw [← mul_assoc] at hu;rw [mul_assoc 4 (4*mulBase 1)];omega)
  have h₃ : n+n ≤ 2^(1*n+1) := by
    rw [one_mul,pow_succ,mul_two];exact Nat.add_le_add Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hm : 1 ≤ width u := one_le_pow₀ Nat.one_le_two_pow
  apply (Nat.mul_le_mul (show width u*t+width u*t+t ≤ 2^2*(width u*t) by
    have := Nat.le_mul_of_pos_left t hm
    omega) h₃).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ h₁))).trans
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold radius₀
  simp only [add_mul]
  omega

#print axioms width_bound
#print axioms radius_bound
end Cyclic.Orders.Joint.Walks
end
