import OrdersFractionRepair

/-! Use one set of opposite-pair coordinates for
all components of the original vector, including when a
component list is empty. -/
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


structure Opposite.Expansion (P : Opposite p r) (J : Retraction W) (B t : ℕ)
    (D : Point (ZMod p) → Prop) (i : Fin 3) where
  C : P.Data J B t D i
  Q : Fin r → BiAffine C.left C.right
  b : Vec C.q →ₗ[ℝ] Vec r
  c : Vec C.k →ₗ[ℝ] Vec r
  readout : ∀ x y, shadow D i x y →
    P.repaired J (x,y) = (fun j => (Q j).eval (C.X x) (C.V y)) +
      b (C.θ x y) + b (cast C.q (C.w x y)) + c (cast C.k (C.z x y))

theorem Opposite.Fractional.expand (h : P.Fractional J B t D i) :
    Nonempty (P.Expansion J B t D i) := by
  obtain ⟨C⟩ := h
  choose Q b c hv using fun j => Opposite.repaired_read C (LinearMap.proj j)
  refine ⟨⟨C,Q,LinearMap.pi (fun j => dot (b j)),LinearMap.pi (fun j => dot (c j)),?_⟩⟩
  intro x y hxy
  funext j
  exact hv j x y hxy

def Opposite.Expansion.value (H : P.Expansion J B t D i) (u : ZMod p × ZMod p) :=
  (fun j => (H.Q j).eval (H.C.X u.1) (H.C.V u.2)) +
    H.b (H.C.θ u.1 u.2) + H.b (cast H.C.q (H.C.w u.1 u.2)) + H.c (cast H.C.k (H.C.z u.1 u.2))

lemma Opposite.Expansion.actual (H : P.Expansion J B t D i) (x : Point (ZMod p)) (hx : D x) :
    P.repaired J (companion i x) = H.value (companion i x) :=
  H.readout _ _ (present_pair hx i)

#print axioms Opposite.Fractional.expand
#print axioms Opposite.Expansion.actual

end Cyclic.Orders.Joint.Response
end
