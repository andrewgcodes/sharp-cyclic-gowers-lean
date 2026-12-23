import OrdersRebaseTriplePairing

/-! The normalized scalar is fixed before the low modulus.
Each choice of the latter has one model and one decoder for
the original orbit and all its shifted observations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open scoped ComplexConjugate
open Gowers
open Sharp (eps)
open ArrayLift (Layer profile)
variable {N p n C A K : ℕ}


def result (C n : ℕ) (g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (eps (readBits C*n+1) : ℂ) * conj (g x)

def JointWitness (K n p : ℕ) [NeZero p] {N : ℕ} [NeZero N] (Q : ZMod N → ℂ) : Prop :=
  ∃ d ≤ K*n^2, ∃ G : Nil.Model d, G.step = 3 ∧ G.Realized ∧
      ArrayLift.IntegerLaw G ∧ ArrayLift.SignedAxes G ∧
    G.Rationality 1 ∧ G.PresentationHeight 1 ∧ profile G.w 3 K n ∧
    Fintype.card (Layer G.w 3) = 1 ∧
    ∃ a b c, ClockTriple N p G a b c ∧
    ∃ (D : Vec d → ℂ) (L : ℝ), 0 ≤ L ∧ G.Invariant D ∧
      (∀ x, ‖D x‖ + L ≤ 1) ∧
      (∀ x y, ‖D x - D y‖ ≤ L * G.dist x y) ∧
      (∀ x y, ‖D x - D y‖ ≤ L * G.wordDist x y) ∧
      (∀ x, D (G.orbit a x) = Q x) ∧
      ∀ (x : ZMod N) (z : Low p), D (visit G a b c x z) = (gate z : ℂ) * Q (x+shift z)

theorem JointForm.witness [NeZero N] [NeZero p] {g : ZMod N → ℂ}
    (h : JointForm C n (observed p g)) (hn : 1 ≤ n) (hw : widthBudget C ≤ K) :
    JointWitness K n p (result C n g) := by
  obtain ⟨d,hd,G,hk,hG,hInt,hAxes,h₁,h₂,hp,ht,a,b,c,hT,D,hD,he,hv⟩ := h.observe hn
  have hL : 0 ≤ eps (readBits C*n+1)*(2:ℝ)^(readBits C*n) :=
    mul_nonneg (Sharp.Select.eps_pos _).le (by positivity)
  have hs := scale_decoder hD
  refine ⟨d,hd.trans (Nat.mul_le_mul_right _ hw),G,hk,hG,hInt,hAxes,h₁,h₂,?_,ht,a,b,c,hT,
    scaleRead (readBits C*n) D,_,hL,hs.invariant,scale_norm hD,hs.2,hs.word hL,?_,?_⟩
  · exact fun i hi hi' => (hp i hi hi').trans (Nat.mul_le_mul_right _ hw)
  · intro x
    rw [scaleRead,he]
    rfl
  intro x z
  rw [scale_visit _ he hv,scaleRead,he]
  rfl

theorem JointWitness.disk [NeZero N] [NeZero p] {Q : ZMod N → ℂ}
    (h : JointWitness K n p Q) : Bdd Q := by
  obtain ⟨_,_,G,_,_,_,_,_,_,_,_,a,_,_,_,D,L,hL,_,hb,_,_,he,_⟩ := h
  intro x
  rw [← he]
  exact (le_add_of_nonneg_right hL).trans (hb (G.orbit a x))

#print axioms JointForm.witness
#print axioms JointWitness.disk

end Cyclic.Orders.Joint.Rebase
end
