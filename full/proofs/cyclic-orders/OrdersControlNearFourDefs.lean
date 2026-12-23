import OrdersNearFourDefs
import OrdersControlQuant

/-! A linear orbit for a complete block. The group element is chosen
once, before any decoder is specified. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

variable {d D N p : ℕ} [NeZero N] [NeZero p]

def BlockReads (G : Model d) (J : Model D) (B L : ℝ) (u : ZMod p → Vec d)
    (t : ZMod N) (q : ℕ) (g : Vec D) : Prop :=
  ∀ {F : Vec d → ℂ}, G.Decoder 1 B F →
    ∃ F', J.Decoder 1 L F' ∧ ∀ x, F' (J.orbit g x) =
      Gowers.pullTest t q (fun y => F (u y)) x

def UniformBlock (G : Model d) (J : Model D) (B L : ℝ) : Prop :=
  ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec d}, G.Polynomial u →
    ∀ (t : ZMod N) (q : Fin (Gowers.copies N p)),
      ∃ g, J.Linear N g ∧ (∀ l, 0 < l → l < N → ¬integral (J.pow g l)) ∧
        BlockReads G J B L u t q.val g

def blockIndex (p : ℕ) (t : ZMod N) (q : ℕ) (x : ZMod N) : ZMod p :=
  ((x-t).val + N*q : ℕ)

end Cyclic.Orders.NearFour
end
