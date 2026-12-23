import OrdersRebaseClockTriple

/-! One decoder recovers both the original signal and all
its tapered shifts. The geometry, layer counts and unit heights
refer to this same ordered model. -/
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


open Shear (jointBudget decoderBits)
open ArrayLift (profile Layer)

def widthBudget (C : ℕ) := jointBudget (C+5)
def readBits (C : ℕ) := decoderBits (C+5) (11+C)

theorem JointForm.realize [NeZero N] [NeZero p] {f : JointTime N p → ℂ}
    (h : JointForm C n f) (hn : 1 ≤ n) :
    ∃ d ≤ widthBudget C*n^2, ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
      ArrayLift.IntegerLaw G ∧ ArrayLift.SignedAxes G ∧
      G.Rationality 1 ∧ G.PresentationHeight 1 ∧ profile G.w 3 (widthBudget C) n ∧
      Fintype.card (Layer G.w 3) = 1 ∧
      ∃ a b c, ClockTriple N p G a b c ∧
      ∃ D, G.Decoder 1 ((2:ℝ)^(readBits C*n)) D ∧
        ∀ x z, D (visit G a b c x z) = f (x,z) := by
  obtain ⟨r,hr,s,hs,U,V,w,F,H,hf,rfl⟩ := h
  obtain ⟨hr',hs'⟩ := packed_width hn hr hs
  obtain ⟨h₁,h₂⟩ := Shear.combined_heights r s
  obtain ⟨a,b,c,hT,ha,hb,hc⟩ := hf.generators F H
  obtain ⟨D,hD,he⟩ := hf.common.priced F H hn hr' hs' (packed_rate hn C)
  exact ⟨total r s,Shear.total_bound hn hr' hs',combined r s,Shear.combined_step r s,
    Shear.combined_realized r s,Shear.combined_integer r s,Shear.combined_signed r s,
    h₁,h₂,Shear.combined_profile hn hr' hs',Shear.top_card r s,
    a,b,c,hT,D,hD,fun x z => he _ _ (visit_represents hf ha hb hc x z)⟩

theorem JointForm.observe [NeZero N] [NeZero p] {f : ZMod N → ℂ}
    (h : JointForm C n (observed p f)) (hn : 1 ≤ n) :
    ∃ d ≤ widthBudget C*n^2, ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
      ArrayLift.IntegerLaw G ∧ ArrayLift.SignedAxes G ∧
      G.Rationality 1 ∧ G.PresentationHeight 1 ∧ profile G.w 3 (widthBudget C) n ∧
      Fintype.card (Layer G.w 3) = 1 ∧
      ∃ a b c, ClockTriple N p G a b c ∧
      ∃ D, G.Decoder 1 ((2:ℝ)^(readBits C*n)) D ∧
        (∀ x, D (G.orbit a x) = f x) ∧
        ∀ (x : ZMod N) (z : Low p), D (visit G a b c x z) = (gate z : ℂ) * f (x + shift z) := by
  obtain ⟨d,hd,G,hk,hG,hInt,hAxes,h₁,h₂,hp,ht,a,b,c,hT,D,hD,he⟩ := h.realize hn
  refine ⟨d,hd,G,hk,hG,hInt,hAxes,h₁,h₂,hp,ht,a,b,c,hT,D,hD,?_,fun x z => he x z⟩
  intro x
  simpa only [visit_base,observed_base] using he x 0

#print axioms JointForm.realize
#print axioms JointForm.observe

end Cyclic.Orders.Joint.Rebase
end
