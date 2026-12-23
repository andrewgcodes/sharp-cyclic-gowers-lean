import OrdersFractionFifth

/-! Substitute the genuine projected pair into
every linear functional of the repaired vector. The part
in the image of the retraction is an ordinary biaffine form. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
open Reclose (Retraction)
open Tall (labelExp wordExp entropyExp)
variable {S} [Tall.Scale] {i : Fin 3} {E : Point (ZMod p) → Prop} {A B t : ℕ}
    {W : Submodule ℝ (Vec r)} {P : Opposite p r} {J : Retraction W}
open NearFour (BiAffine)
open NearFour.Exact
open NearFour.Exact.KernelGrid (cast)
open NearFour.Exact.Periods (dot)
open NearFour.Exact.BothAxes (plus eval_plus)


abbrev Opposite.Data (P : Opposite p r) (J : Retraction W)
    (B t : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  Fraction.Certificate B t (fun z => shadow D i z.1 z.2) P.X P.Y (P.remainder J)

lemma Opposite.base_form (C : P.Data J B t D i) (L : Vec r →ₗ[ℝ] ℝ) :
    ∃ Q : BiAffine C.left C.right, ∀ x y,
      L (J.P (P.base x y)) = Q.eval (C.X x) (C.V y) := by
  obtain ⟨a,ha⟩ := C.extX
  obtain ⟨b,hb⟩ := C.extV
  obtain ⟨u,hu⟩ := Fraction.dot_of_linear (L.comp J.P)
  refine ⟨Axis.pull (Pivot.combine u P.Q) a b,fun x y => ?_⟩
  rw [Axis.eval_pull,ha,hb,Pivot.eval_combine]
  exact (hu (P.base x y)).symm.trans (Periods.dot_apply _ _)

theorem Opposite.repaired_read (C : P.Data J B t D i) (L : Vec r →ₗ[ℝ] ℝ) :
    ∃ (Q : BiAffine C.left C.right) (b : Vec C.q) (c : Vec C.k),
      ∀ x y, shadow D i x y → L (P.repaired J (x,y)) =
        Q.eval (C.X x) (C.V y) + dot b (C.θ x y) + dot b (cast C.q (C.w x y)) +
          dot c (cast C.k (C.z x y)) := by
  obtain ⟨Q,hQ⟩ := Opposite.base_form C L
  obtain ⟨R,b,c,hr⟩ := C.read L
  refine ⟨plus Q R,b,c,?_⟩
  intro x y h
  change L (J.P (P.base x y) + P.remainder J x y) = _
  rw [map_add,hQ,hr x y h,eval_plus]
  abel

#print axioms Opposite.base_form
#print axioms Opposite.repaired_read

end Cyclic.Orders.Joint.Response
end
