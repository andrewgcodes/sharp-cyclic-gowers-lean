import OrdersArityForward

/-! At fixed clock and shift remove all the
factors that omit a label, preserving the actual derivative
of the original function in the comparison. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p] {f : ZMod p → ℂ}


def localScore (f : ZMod p → ℂ) (V : X p r → ZMod p → ℂ) (b u : ZMod p) :=
  𝔼 h, avg f (Fin.cons u h : X p (r+1)) * endpoint V b u h

def cleanScore (f : ZMod p → ℂ) (V : X p r → ZMod p → ℂ) (b u : ZMod p) (c : X p r) :=
  (𝔼 h, avg f (Fin.cons u h : X p (r+1)) * phaseDiff (endpoint V b u) c h).re

theorem clean_step (hr : 1 ≤ r) (hf : Bdd f) (V : X p r → ZMod p → ℂ)
    {B : Fin r → X p r → ZMod p → ℂ} (hb : omitFactors B) (b u : ZMod p) :
    ‖localScore f (withFactors V B) b u‖^(2^r) ≤ 𝔼 c, cleanScore f V b u c := by
  have hu (i : Fin r) : Bdd (endpoint (B i) b u) := by
    intro h
    rw [endpoint,paired,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hb.1 i h _) (norm_nonneg _) (hb.1 i h _)
  have he (i : Fin r) (h : X p r) (a : ZMod p) :
      endpoint (B i) b u (Function.update h i a) = endpoint (B i) b u h := by
    rw [endpoint,endpoint,hb.2]
  have H := Flag.Removal.remove hr (fun _ => clockDiff f u) (fun _ => clockDiff_bdd hf u)
    (endpoint V b u) (fun i => endpoint (B i) b u) hu he
  have eq (h : X p r) :
      (𝔼 x, corner (fun _ => clockDiff f u) h x *
        (endpoint V b u h * ∏ i, endpoint (B i) b u h)) =
      avg f (Fin.cons u h : X p (r+1)) * endpoint (withFactors V B) b u h := by
    rw [← expect_mul,endpoint_product,← clockDiff_avg]
    rfl
  simp only [eq,clockDiff_avg] at H
  exact H

#print axioms clean_step

end Cyclic.Orders.Joint.Arity
end
