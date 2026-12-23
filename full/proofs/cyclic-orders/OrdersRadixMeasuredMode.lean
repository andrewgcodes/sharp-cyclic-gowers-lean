import OrdersRadixHighPeriod

/-! Record all decoder samples on the joint product. The
high variable has its own exact period, and on narrow low
inputs the samples are those of the original packed signal. -/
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


def Mode (P p K n : ℕ) [NeZero P] [NeZero p] (W : Low p → ZMod P → ℂ) : Prop :=
  ∃ d ≤ K*n^2, ∃ G : Model d, G.step = 3 ∧ G.Realized ∧
      ArrayLift.IntegerLaw G ∧ ArrayLift.SignedAxes G ∧
    G.Rationality 1 ∧ G.PresentationHeight 1 ∧ ArrayLift.profile G.w 3 K n ∧
    Fintype.card (ArrayLift.Layer G.w 3) = 1 ∧
    ∃ a b c, ClockTriple P p G a b c ∧
    ∃ (F : Vec d → ℂ) (L : ℝ), 0 ≤ L ∧ G.Invariant F ∧
      (∀ x, ‖F x‖ + L ≤ 1) ∧
      (∀ x y, ‖F x - F y‖ ≤ L * G.dist x y) ∧
      (∀ x y, ‖F x - F y‖ ≤ L * G.wordDist x y) ∧
      ∀ z v, F (visit G a b c v z) = W z v

variable [NeZero p] [NeZero P]

theorem Mode.disk {W : Low p → ZMod P → ℂ} (h : Mode P p K n W) (z : Low p) :
    Bdd (W z) := by
  obtain ⟨_,_,G,_,_,_,_,_,_,_,_,a,b,c,_,_,_,hL,_,hb,_,_,he⟩ := h
  intro v
  rw [← he]
  exact (le_add_of_nonneg_right hL).trans (hb (visit G a b c v z))

theorem sample_mode (h : Rebase.JointWitness K n p Q) :
    ∃ W, Mode P p K n W ∧ ∀ z, Narrow z → ∀ v, W z v = sample Q z v := by
  obtain ⟨d,hd,G,hk,hG,hInt,hAxes,h₁,h₂,hp,ht,a,b,c,hT,F,L,hL,hi,hb,hc,hw,_,he⟩ := h
  let a' := G.pow a (p^2)
  refine ⟨fun z v => F (visit G a' b c v z),
    ⟨d,hd,G,hk,hG,hInt,hAxes,h₁,h₂,hp,ht,a',b,c,high_period hT,F,L,hL,hi,hb,hc,hw,
      fun _ _ => rfl⟩,?_⟩
  exact fun z hz v => read_sample he hz v

#print axioms Mode.disk
#print axioms sample_mode

end Cyclic.Orders.Joint.Radix
end
