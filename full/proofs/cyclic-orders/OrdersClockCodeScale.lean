import OrdersClockCodePatch

/-! Uniform constants for the whole family of cyclic
groups of order at most twice two to the power n². -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



theorem patch :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n m d e : ℕ} [NeZero m], 2 ≤ n → e ≤ n →
      m ≤ 2^(n^2+1) → d ≤ 2^(48*n) →
      ∀ {W : Vec d} {f : ZMod m → ℝ},
      Walks.Palette n (boxBalls e W) f → Patch (C*n) W f := by
  obtain ⟨B,hB,h⟩ := reads
  obtain ⟨A,hA,h'⟩ := digits
  refine ⟨12+5*B+6*A,by omega,?_⟩
  intro n m d e _ hn he hm hd W f hf
  obtain ⟨r,a,z,hz⟩ := h' hn hm
  refine local_formula hf (h hn hd hf) hz ?_
  simp only [add_mul,mul_assoc]
  omega

#print axioms patch
end Cyclic.Orders.Joint.Digits
end
