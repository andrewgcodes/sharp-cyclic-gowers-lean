import OrdersArrayLiftShiftedOrbit
import OrdersCoordRealize

/-! Integer powers of commuting vectors commute in the
original coordinate group. This is an identity before any
projection to the quotient. -/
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


theorem real_power_cast (G : Model d) (x : Vec d) (l : ℤ) :
    G.ofVec (G.powerReal x (l:ℝ)) = G.ofVec x ^ l := by
  obtain ⟨i,j,rfl⟩ : ∃ i j : ℕ, l = (i:ℤ)-j := ⟨l.toNat,(-l).toNat,by omega⟩
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,power_difference,
    zpow_sub,zpow_natCast,zpow_natCast,← G.ofVec_pow,← G.ofVec_pow]
  rfl

theorem power_commutes (h : G.mul a b = G.mul b a) (s t : ℤ) :
    G.mul (G.powerReal a (s:ℝ)) (G.powerReal b (t:ℝ)) =
      G.mul (G.powerReal b (t:ℝ)) (G.powerReal a (s:ℝ)) := by
  have hh : Commute (G.ofVec a) (G.ofVec b) := congrArg G.ofVec h
  have ht := ((hh.zpow_left s).zpow_right t).eq
  rw [← real_power_cast,← real_power_cast] at ht
  exact G.ofVec.injective ht

lemma exchange (h : G.mul b a' = G.mul a' b) (a b' : Vec d) :
    G.mul (G.mul a b) (G.mul a' b') = G.mul (G.mul a a') (G.mul b b') := by
  rw [G.assoc,← G.assoc b,h,G.assoc a' b,G.assoc a a']

lemma commute_pair (hb : G.mul c a' = G.mul a' c) (hc : G.mul c b' = G.mul b' c) :
    G.mul c (G.mul a' b') = G.mul (G.mul a' b') c := by
  rw [← G.assoc,hb,G.assoc,hc,G.assoc]

#print axioms real_power_cast
#print axioms power_commutes
#print axioms exchange
#print axioms commute_pair

end Cyclic.Orders.Joint.ArrayLift
end
