import OrdersClockCodeCenter

/-! The affine part of a mixed lift supplies an exact
integer word on the original list, after the occurrence of the
large unknown coefficients has been evaluated. -/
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



theorem recover (c : Y d) (L : Vec l →ₗ[ℝ] Y d) (β : Vec l)
    (P : Fin r → Vec l) (W : Vec d) :
    ∃ (a : ℝ) (R : Fin r → ℝ), ∀ {b n q : ℕ} {z : Fin r → ℤ} {x : ℝ},
      r ≤ n → (∀ j, (z j).natAbs ≤ 2^n) →
      Close (step W ⊥) (2^b) (q • real W ⊥ x - project W ⊥ (c + L (β + eval P z))) →
      IBox (b+2*n+2) W (q • x - (a + eval R z)) := by
  let L' := (project W ⊥).comp L.toAddMonoidHom
  let c' := project W ⊥ (c + L β)
  let P' : Fin r → Space W ⊥ := fun j => L' (P j)
  refine ⟨Corners.scalar c',Corners.scalar ∘ P',?_⟩
  intro b n q z x hr hz h
  apply center hr hz
  rw [map_nsmul]
  have he : project W ⊥ (c + L (β + eval P z)) = c' + eval P' z := by
    rw [L.map_add,← add_assoc,map_add]
    exact congrArg (c' + ·) (Menu.eval_map L' P z).symm
  rw [he] at h
  exact h

#print axioms recover
end Cyclic.Orders.Joint.Digits
end
