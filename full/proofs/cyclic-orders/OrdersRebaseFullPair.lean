import OrdersRebaseFaithful

/-! Keep the exact shifted scalar with both tuples.
The widths and common guard are independent of the sizes
of the two low clocks and of the original modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm Based HasClock value combined jointPoint sensitivity)
variable {N p n C : ℕ} {I : Type} {U : I → Vec r} {V : I → Vec s} {w : I → ℂ}


def JointForm (C n : ℕ) {I : Type} [AddCommGroup I] (f : I → ℂ) : Prop :=
  ∃ r ≤ C*n+5, ∃ s ≤ C*n^2+5, ∃ (U : I → Vec r) (V : I → Vec s)
    (w : I → ℂ) (F : CubicForm r) (H : QuadraticForm s),
    FaithfulPair (2048*(2:ℝ)^(C*n)) U V w ∧ f = signal F H U V w

theorem NormalForm.joint [NeZero N] (p : ℕ) [NeZero p] {f : ZMod N → ℂ}
    (h : NormalForm C n f) : JointForm C n (observed p f) := by
  obtain ⟨r,hr,s,hs,X,Y,W,F,H,hb,_,rfl⟩ := h
  have hp := packed_faithful (p:=p) hb
  rw [show (32:ℝ)*(64*2^(C*n)) = 2048*2^(C*n) by ring] at hp
  exact ⟨r+3,by omega,s+3,by omega,packed p X,packed p Y,observed p W,
    shiftCubic (slope p (X 1)) 0 0 F,shiftQuadratic (slope p (Y 1)) 0 0 H,
    hp,(packed_signal p F H X Y W).symm⟩

open Gowers
open Sharp (eps)

theorem joint_normal (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (N : ℕ) [NeZero N],
    ∀ f : ZMod N → ℂ, Bdd f → eps (A*n) ≤ Gowers.U 4 f →
    ∃ g, Bdd g ∧ eps (max (A+2) C*n) ≤ corr f g ∧
      ∀ (p : ℕ) [NeZero p], JointForm C n (observed p g) := by
  obtain ⟨C,hC,H⟩ := normal_every A
  refine ⟨C,hC,?_⟩
  intro n hn N _ f hf hu
  obtain ⟨g,hg,hb,hc⟩ := H n hn N f hf hu
  exact ⟨g,hb,hc,fun p _ => hg.joint p⟩

#print axioms NormalForm.joint
#print axioms joint_normal

end Cyclic.Orders.Joint.Rebase
end
