import OrdersRadixPairHit
import OrdersModelCube

/-! The high orbit is the original generator raised to
the square of the low modulus. Its standard representative
agrees literally before any lattice correction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
variable {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}
variable {η : ℝ}
open Rebase (ClockTriple word visit)
open Nil (Vec Model)
variable {d n K : ℕ} {G : Model d} {a b c : Vec d}


lemma high_val [NeZero P] [NeZero p] (v : ZMod P) :
    (high p v).val = p^2*v.val := by
  have hp : 0 < p^2 := pow_pos (NeZero.pos p) _
  have ht : p^2*v.val < P*p^2 := by
    rw [Nat.mul_comm P]
    exact Nat.mul_lt_mul_of_pos_left v.val_lt hp
  have he : high p v = ((p^2*v.val : ℕ) : ZMod (P*p^2)) := by
    rw [high,Nat.cast_mul,Nat.cast_pow]
  rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt ht]

lemma high_orbit [NeZero P] [NeZero p] (G : Model d) (a : Vec d) (v : ZMod P) :
    G.orbit a (high p v) = G.orbit (G.pow a (p^2)) v := by
  rw [Model.orbit,Model.orbit,high_val,G.pow_mul]

lemma high_visit [NeZero P] [NeZero p] (G : Model d) (a b c : Vec d)
    (z : Low p) (v : ZMod P) :
    visit G a b c (high p v) z = visit G (G.pow a (p^2)) b c v z := by
  rw [visit,visit,high_orbit]

lemma commute_power (h : G.mul a b = G.mul b a) (m : ℕ) :
    G.mul (G.pow a m) b = G.mul b (G.pow a m) := by
  induction m with
  | zero => rw [G.pow_zero,G.zero_mul,G.mul_zero]
  | succ m ih => rw [G.pow_succ,G.assoc,h,← G.assoc,ih,G.assoc]

#print axioms high_val
#print axioms high_orbit
#print axioms high_visit
#print axioms commute_power

end Cyclic.Orders.Joint.Radix
end
