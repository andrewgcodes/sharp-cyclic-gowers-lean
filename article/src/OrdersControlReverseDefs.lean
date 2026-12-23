import OrdersVariableDefs

/-! A fixed family with varying integral coefficients and the original
signed choices. Only the common family changes as the weight decreases. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j h a b L n d : ℕ}

def ReverseEq (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ)
    (c : Params k H) : Prop :=
  (∑ w, ((∑ i, (z w i : ℝ) * P i (slot w c)) + (-1:ℝ)^w.card * f w (slot w c))) = 0

def ReverseHit (k L : ℕ) (P : Fin d → H → ℝ) (T : H → H → ℝ) (c : Params k H) : Prop :=
  ∃ z, (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ ReverseEq P z (fun w => T (slot w c)) c

def ReverseStage (k h L : ℕ) (T : H → H → ℝ) (E : Params k H → Prop) : Prop :=
  ∃ d ≤ L, ∃ P : Fin d → H → ℝ, (∀ i, NP h L (P i)) ∧
    ∀ c, E c → ReverseHit k L P T c

end Cyclic.Orders.Agreement
end
