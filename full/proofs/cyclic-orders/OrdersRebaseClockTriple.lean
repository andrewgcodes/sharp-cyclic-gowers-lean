import OrdersRebaseTriplePowers

/-! Choose the three generators from the same two tuples.
The exact return criterion on all three exponents gives the
least period of the first generator as a special case. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open Shear (CubicForm QuadraticForm combined jointPoint total)
variable {N p n C d r s : ℕ} {B : ℝ}
variable {U : JointTime N p → Vec r} {V : JointTime N p → Vec s}
variable {w : JointTime N p → ℂ} {F : CubicForm r} {H : QuadraticForm s}


structure ClockTriple (N p : ℕ) (G : Nil.Model d) (a b c : Vec d) : Prop where
  first : G.mul a b = G.mul b a
  second : G.mul a c = G.mul c a
  low : G.mul b c = G.mul c b
  period : ∀ i j k : ℕ, integral (word G a b c i j k) ↔ N ∣ i ∧ p ∣ j ∧ p ∣ k

variable {G : Nil.Model d} {a b c : Vec d}

lemma ClockTriple.main (h : ClockTriple N p G a b c) (i : ℕ) :
    integral (G.pow a i) ↔ N ∣ i := by
  simpa only [word,G.pow_zero,G.mul_zero,dvd_zero,and_true] using h.period i 0 0

lemma ClockTriple.main_period (h : ClockTriple N p G a b c) :
    G.Linear N a ∧ ∀ i : ℕ, 0 < i → i < N → ¬integral (G.pow a i) :=
  ⟨(h.main N).mpr dvd_rfl,fun i hi hn =>
    (h.main i).not.mpr (Nat.not_dvd_of_pos_of_lt hi hn)⟩

lemma visit_base [NeZero N] [NeZero p] (G : Nil.Model d) (a b c : Vec d) (x : ZMod N) :
    visit G a b c x (0 : Low p) = G.orbit a x := by
  simp [visit,Nil.Model.orbit]

theorem FaithfulPair.generators (h : FaithfulPair B U V w) (F : CubicForm r)
    (H : QuadraticForm s) :
    ∃ a b c, ClockTriple N p (combined r s) a b c ∧
      Represents F H U V (mainAxis N p) a ∧ Represents F H U V (lowFirst N p) b ∧
      Represents F H U V (lowSecond N p) c := by
  have ha := represents_point F H U V (mainAxis N p)
  have hb := represents_point F H U V (lowFirst N p)
  have hc := represents_point F H U V (lowSecond N p)
  exact ⟨_,_,_,⟨ha.commute hb,ha.commute hc,hb.commute hc,word_period h ha hb hc⟩,ha,hb,hc⟩

#print axioms ClockTriple.main
#print axioms ClockTriple.main_period
#print axioms visit_base
#print axioms FaithfulPair.generators

end Cyclic.Orders.Joint.Rebase
end
