import OrdersArrayLiftScaleProfile

/-! Let the input box have B times as many bits as the scale.
One orbit still recovers all the translated values of the original
function, and both metric estimates have a common rate. -/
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
variable {ι : Type} {v : ι → ZMod N} {u : ι → Low p}
variable {B A' n' : ℕ}


theorem scaled_visit [NeZero N] [NeZero p] (D : Placement m (B*n) v u)
    (hl : IntegerLaw G) (hs : SignedAxes G) (hg : G.step = k)
    (hp : profile G.w k A n) (hk : 1 ≤ k) (hn : 1 ≤ n) (hb : 1 ≤ B) (hm : m ≤ A*n)
    (ht : ClockTriple N p G a b c) (hF : G.Decoder 1 1 F) {W : Low p → ZMod N → ℂ}
    (he : ∀ z t, F (visit G a b c t z) = W z t) :
    Nonempty (JointReadout k (placedCost k A B) (placedRate k A B) n
      (fun i z t => W (z+u i) (t+v i))) := by
  subst k
  have hbn : n ≤ B*n := Nat.le_mul_of_pos_left _ hb
  obtain ⟨e,hd,H,hk',hH,h₁,h₂,hInt,hAxes,hp',x,y,z,hT,R,hR,hr⟩ :=
    placed_visit D hl hs (hp.enlarge le_rfl hbn) hk (hn.trans hbn)
      (hm.trans (Nat.mul_le_mul_left _ hbn)) ht hF
  rw [mul_pow,← Nat.mul_assoc] at hd
  refine ⟨⟨e,hd,H,hk',hH,h₁,h₂,hInt,hAxes,hp'.scale_back hb,x,y,z,hT,R,?_,?_⟩⟩
  · intro i
    rw [placedRate,Nat.mul_assoc]
    exact hR i
  intro i t s
  exact (hr i t s).trans (he _ _)

#print axioms scaled_visit

end Cyclic.Orders.Joint.ArrayLift
end
