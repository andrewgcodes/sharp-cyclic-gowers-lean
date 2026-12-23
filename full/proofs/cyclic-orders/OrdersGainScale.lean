import OrdersGainBound

/-! All four bounds for the input table are fixed
before the prime. The maximum rank arises at the smallest allowed
exponent, b equal to two. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gain
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]


open Response.Return.Anchored.Plan.Packet (labelBits)

def allowance (m c r R e J v w : ℕ) :=
  1 + 8*v + 3*((c*9+2)*m) + ((1+m+m)*(3*r)+2*R)
    + (c*9+e+J+w+12)

structure Ready (s t m c r R e J v w : ℕ) : Prop where
  size : t ≤ s
  mass : 8*v ≤ s
  length : labelBits c m ≤ s^2
  width : (1+m+m)*(3*r)+2*R ≤ s^3
  cost : Corners.digits 2 t t J (c*9+(2+e)) (w+5) ≤ s



lemma words_rate (ht : 1 ≤ t) (hb : 2 ≤ b) (m r R : ℕ) :
    (1+m*t^b+m*t^b)*(3*(r*t^(b+1)))+2*(R*t^(2*b+2)) ≤
      ((1+m+m)*(3*r)+2*R)*(t^b)^3 := by
  have h₁ : (1+m*t^b+m*t^b) ≤ (1+m+m)*t^b := by
    have h := Nat.one_le_pow b t ht
    rw [add_mul,add_mul,one_mul]
    omega
  have h₂ : t^(b+1) ≤ (t^b)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ht (by omega)
  have h₃ : t^(2*b+2) ≤ (t^b)^3 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ht (by omega)
  apply (Nat.add_le_add (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_left r h₂))) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left R h₃))).trans_eq
  ring

lemma alphabet_rate (ht : 1 ≤ t) (m c b : ℕ) :
    labelBits (c*t^b) (m*t^b) ≤ 3*((c*9+2)*m)*(t^b)^2 := by
  have h₁ : c*t^b*9+2 ≤ (c*9+2)*t^b := by
    have h := Nat.one_le_pow b t ht
    rw [add_mul,mul_right_comm c 9]
    omega
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (m*t^b) h₁)).trans_eq (by ring)

#print axioms words_rate
#print axioms alphabet_rate
end Cyclic.Orders.Joint.Gain
end
