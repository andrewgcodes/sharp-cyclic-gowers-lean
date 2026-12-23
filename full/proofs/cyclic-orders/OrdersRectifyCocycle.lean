import OrdersRectifyBezout

/-! Split the original defects, keeping both identities used
by the modal correction. They are identities on the true
domain of addition. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X : Type} [AddCommGroup X]

def defect (f : X → G) (x y : X) := f x+f y-f (x+y)
def Valid (S : X → Prop) (x y : X) := S x ∧ S y ∧ S (x+y)

structure Parts (π : E →+ G) (S : X → Prop) (f : X → G) (M : ℕ) (R : ℝ) where
  z : X → X → E
  small : ∀ x y, Valid S x y → ‖z x y‖ ≤ R
  bounded : ∀ x y, Valid S x y → TorsionAt M (defect f x y-π (z x y))

def Parts.tau {S : X → Prop} {f : X → G} (P : Parts π S f M R) (x y : X) :=
  defect f x y - π (P.z x y)

theorem get_parts {S : X → Prop} {f : X → G}
    (ha : ∀ x y, Valid S x y → Admissible π M R (defect f x y)) :
    Nonempty (Parts π S f M R) := by
  choose! z hz he using fun x y hv => split (ha x y hv)
  exact ⟨⟨z,hz,he⟩⟩

namespace Parts
variable {S : X → Prop} {f : X → G} (P : Parts π S f M R)

theorem flip (h : Long π L) (hL : (M:ℝ)^4*(4*R) ≤ L) (x y z : X)
    (h₁ : Valid S x y) (h₂ : Valid S (x+y) z)
    (h₃ : Valid S x z) (h₄ : Valid S (x+z) y) :
    P.tau x y + P.tau (x+y) z = P.tau x z + P.tau (x+z) y := by
  refine separate h hL (P.small _ _ h₁) (P.small _ _ h₂)
    (P.small _ _ h₃) (P.small _ _ h₄) (P.bounded _ _ h₁) (P.bounded _ _ h₂)
    (P.bounded _ _ h₃) (P.bounded _ _ h₄) ?_
  unfold defect
  rw [add_right_comm x y z]
  abel

theorem telescope (h : Long π L) (hL : (M:ℝ)^4*(4*R) ≤ L) (x y z : X)
    (h₁ : Valid S x y) (h₂ : Valid S (x+y) z)
    (h₃ : Valid S x (y+z)) (h₄ : Valid S y z) :
    P.tau x y + P.tau (x+y) z = P.tau x (y+z) + P.tau y z := by
  refine separate h hL (P.small _ _ h₁) (P.small _ _ h₂)
    (P.small _ _ h₃) (P.small _ _ h₄) (P.bounded _ _ h₁) (P.bounded _ _ h₂)
    (P.bounded _ _ h₃) (P.bounded _ _ h₄) ?_
  unfold defect
  rw [add_assoc x y z]
  abel

#print axioms telescope
end Parts
end Cyclic.Orders.Joint.Rectify
end
