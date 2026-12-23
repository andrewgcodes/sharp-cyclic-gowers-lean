import OrdersArrayLiftTripleTransport

/-! Compose any fixed decoder with the simultaneous
observation map. No new extension is chosen. The same formula
works at every joint clock position, including wraps. -/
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


theorem Observes.decoder (h : Observes G H X φ R n L)
    (hz : Nil.integral z) (hb : ∀ i, |z i| ≤ (2:ℝ)^n) (hF : G.Decoder 1 1 F) :
    H.Decoder 1 ((2:ℝ)^(L*n)) (F ∘ R z) := by
  refine ⟨fun x => hF.1 _,fun x y => ?_⟩
  have he := hF.2 (R z x) (R z y)
  rw [one_mul] at he
  exact he.trans ((h z hz hb).2 x y).2

theorem Observes.agrees (h : Observes G H X φ R n L)
    (hz : Nil.integral z) (hb : ∀ i, |z i| ≤ (2:ℝ)^n) (hF : G.Invariant F) (x : Vec d) :
    (F ∘ R z) (φ x) = F (G.mul (X z) x) :=
  (hF.eq ((h z hz hb).1 x)).symm

theorem Observes.joint [NeZero N] [NeZero p] (h : Observes G H X φ R n L)
    (ht : Transport G H φ) (hz : Nil.integral z) (hb : ∀ i, |z i| ≤ (2:ℝ)^n)
    (hF : G.Invariant F) (a b c : Vec d) (t : ZMod N) (u : Low p) :
    (F ∘ R z) (visit H (φ a) (φ b) (φ c) t u) = F (G.mul (X z) (visit G a b c t u)) := by
  rw [← ht.visit]
  exact h.agrees hz hb hF _

#print axioms Observes.decoder
#print axioms Observes.agrees
#print axioms Observes.joint

end Cyclic.Orders.Joint.ArrayLift
end
