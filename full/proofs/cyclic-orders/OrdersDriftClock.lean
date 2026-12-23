import OrdersDriftHistoric

/-! The homomorphism is defined on the entire prime cycle.
Approximation on the original recurrent set holds for every
pair of its labels. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
open Menu (eval Walk)
variable {p k : ℕ} [Fact (Nat.Prime p)] {S : ZMod p → Prop} {g : ZMod p → ℝ}

theorem clock (hg : Gap U W R) (hR : 4*(2:ℝ)^n ≤ R)
    (hs : eps k ≤ pr S) (hp : 2^(k+1) ≤ p) (h : Flat U n (k+4) S g) :
    ∃ P : ZMod p →+ Space U W,
    (∀ x y, S x → S y → Close (step U W) (2^(n+1)) (real U W (g x-g y)-P (x-y))) ∧
    ∀ t, ∃ w : Walk S (k+2) t,
      Close (step U W) (2^n) (real U W (eval g w.coeff)-P t) := by
  let w := fun t => Classical.choice (Menu.walk S hs hp t)
  obtain ⟨ha,hb⟩ := presented h w
  let f := fun t => real U W (eval g (w t).coeff)
  have H (x y) : Close (step U W) (2^n) (f x+f y-f (x+y)) := by
    unfold f
    rw [← map_add,← map_sub]
    exact box_close (ha x y) W
  obtain ⟨P,hP⟩ := corrected hg hR f H
  refine ⟨P,?_,fun t => ⟨w t,hP t⟩⟩
  intro x y hx hy
  have h' := box_close (hb x y hx hy) W
  rw [map_sub] at h'
  have h'' := h'.add (hP (x-y))
  unfold f at h''
  rwa [sub_add_sub_cancel,← mul_two,← pow_succ] at h''

#print axioms clock
end Cyclic.Orders.Joint.Drift
end
