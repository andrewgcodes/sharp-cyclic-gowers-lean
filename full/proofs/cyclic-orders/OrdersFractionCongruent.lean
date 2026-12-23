import OrdersFractionSelection

/-! Record the congruences of the recentered
fractional coordinates in the enlarged visible variables.
No height bound on the real forms is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
open NearFour.Exact.Periods (idx subsetVec)
variable {r' s' : ℕ}
    {Z' : ZMod p → Vec r'} {Y' : ZMod p → Vec s'}


def translate (P : BiAffine r s) (u : ℝ) : BiAffine r s := {P with const := P.const + u}

lemma translate_eval (P : BiAffine r s) (u : ℝ) (x : Vec r) (y : Vec s) :
    (translate P u).eval x y = P.eval x y + u := by
  simp only [translate,BiAffine.eval]
  ring

lemma angle_congr {Q : Fin d → BiAffine r s} (F : Frame n B U l)
    (a : Fin m → Fin l) (c : Vec m) (hz : Extends Z Z') (hy : Extends Y Y')
    (hf : ∀ x y, D (x,y) → ∀ i, ∃ z : ℤ, f x y i - (Q i).eval (Z x) (Y y) = z) :
    ∃ W : Fin m → BiAffine r' s', ∀ x y, D (x,y) → ∀ i, ∃ z : ℤ,
      angles (onList a (fun x y => F.axis (f x y))) c x y i - (W i).eval (Z' x) (Y' y) = z := by
  obtain ⟨π,hπ⟩ := hz
  obtain ⟨σ,hσ⟩ := hy
  refine ⟨fun i => translate (Axis.pull (Periods.forms F Q (a i)) π σ) (-c i),?_⟩
  intro x y h i
  obtain ⟨z,hz⟩ := Periods.forms_congr F Q (hf x y h) (a i)
  refine ⟨z - ⌊F.axis (f x y) (a i)⌋,?_⟩
  rw [translate_eval,Axis.eval_pull,hπ,hσ,Int.cast_sub,← hz]
  simp only [angles,onList,Int.fract]
  ring

#print axioms translate_eval
#print axioms angle_congr

end Cyclic.Orders.Joint.Fraction
end
