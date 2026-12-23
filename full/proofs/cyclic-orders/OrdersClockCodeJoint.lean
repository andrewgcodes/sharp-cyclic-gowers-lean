import OrdersClockCodeBlock

/-! An integer error digit in every lifted character,
read with the same list of radix digits. -/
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



open NearFour.Anchor (realZ)

lemma encode {Z : ZMod p → Vec l} (hZ : Lifts b Z)
    {a : Fin r → ℕ} {z : ZMod m → Fin r → ℤ} (hz : Radix n a z)
    (y : ZMod p) :
    ∃ (c : Vec l) (P : Fin r → Vec l) (w : ZMod m → Fin l → ℤ),
      (∀ x j, (w x j).natAbs ≤ 2^(2*n+b+2)) ∧
      ∀ x, Z (block y x) = c + eval P (z x) + realZ (w x) := by
  choose c R hc hR h using fun j => represented hZ hz y j
  choose w hw using h
  refine ⟨c,fun i j => R j i,fun x j => w j x,?_,?_⟩
  · intro x j
    exact residual_bound hz.1 (hZ.bound _ _) (hc j) (hR j) (hz.2.1 x) (hw j x)
  intro x
  funext j
  simp only [Pi.add_apply,eval,Finset.sum_apply,Pi.smul_apply]
  exact hw j x

#print axioms encode
end Cyclic.Orders.Joint.Digits
end
