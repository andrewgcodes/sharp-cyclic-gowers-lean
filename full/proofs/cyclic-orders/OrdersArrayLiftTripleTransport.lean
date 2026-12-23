import OrdersArrayLiftPeriodic

/-! Multiplicative transport applies to the same three
commuting generators at all integer sites. The full joint
lattice criterion is unchanged. -/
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


theorem Transport.commutes (h : Transport G H φ) (hc : G.mul a b = G.mul b a) :
    H.mul (φ a) (φ b) = H.mul (φ b) (φ a) := by
  rw [← h.mul,← h.mul,hc]

theorem Transport.word (h : Transport G H φ) (a b c : Vec d) (i j k : ℕ) :
    φ (Rebase.word G a b c i j k) = Rebase.word H (φ a) (φ b) (φ c) i j k := by
  simp only [Rebase.word,h.mul,h.pow]

theorem Transport.triple (h : Transport G H φ) (ht : ClockTriple N p G a b c) :
    ClockTriple N p H (φ a) (φ b) (φ c) := by
  refine ⟨h.commutes ht.first,h.commutes ht.second,h.commutes ht.low,?_⟩
  intro i j k
  rw [← h.word,h.integral,ht.period]

theorem Transport.visit [NeZero N] [NeZero p] (h : Transport G H φ) (a b c : Vec d)
    (t : ZMod N) (u : Low p) :
    φ (Rebase.visit G a b c t u) = Rebase.visit H (φ a) (φ b) (φ c) t u := by
  simp only [Rebase.visit,h.mul,h.orbit]

#print axioms Transport.commutes
#print axioms Transport.word
#print axioms Transport.triple
#print axioms Transport.visit

end Cyclic.Orders.Joint.ArrayLift
end
