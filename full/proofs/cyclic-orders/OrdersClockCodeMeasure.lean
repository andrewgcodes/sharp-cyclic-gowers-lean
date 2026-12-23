import OrdersClockCodeTuple

/-! Represent the entire restriction of the lifted
tuple by an affine function of bounded regular integer coordinates.
Dimensions and joint defect costs stay linear. -/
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

theorem measure {Z : ZMod p → Vec l} (hZ : Lifts b Z)
    {a : Fin r → ℕ} {z : ZMod m → Fin r → ℤ} (hz : Radix n a z)
    (y : ZMod p) :
    ∃ (u : ZMod m → Fin (r+l) → ℤ) (c : Vec l) (P : Fin (r+l) → Vec l),
      Tuple (3*n+2*b+2) u ∧ ∀ x, Z (block y x) = c + eval P (u x) := by
  obtain ⟨c,P,w,hw,he⟩ := encode hZ hz y
  have hu : Tuple n z := ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have hv : Tuple (2*n+2*b+2) w := by
    refine ⟨hZ.size.trans (by omega),fun x j =>
      (hw x j).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    have hr := error_regular (Q:=fun x => Z (block y x)) he hz.2.2.1
      (block_regular hZ.regular y m)
    exact (show Small (n+(b+b+1)) (defect w) from hr).mono (by omega)
  let E : Fin l → Vec l := fun j => Pi.single j 1
  refine ⟨_,c,Fin.append P E,(hu.append hv).mono (by omega),?_⟩
  intro x
  rw [he,add_assoc,← basis_eval]
  exact congrArg (c + ·) (Denom.Exact.ev_append P E (z x) (w x)).symm

#print axioms measure
end Cyclic.Orders.Joint.Digits
end
