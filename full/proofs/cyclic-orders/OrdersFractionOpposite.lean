import OrdersFractionCompress

/-! The actual surviving pair is the residue after
subtracting the integral retraction. The coefficient bounds
are imposed on the original lift. -/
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


def Opposite.remainder (P : Opposite p r) (J : Retraction W) (x y : ZMod p) :=
  P.H (x,y) - J.P (P.H (x,y))

def Opposite.Fractional (P : Opposite p r) (J : Retraction W)
    (B t : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  Nonempty (Fraction.Certificate B t (fun z => shadow D i z.1 z.2) P.X P.Y (P.remainder J))

theorem Opposite.Fractional.mono (h : P.Fractional J A t D i) (hab : A ≤ B)
    (he : ∀ z, E z → D z) : P.Fractional J B t E i :=
  Fraction.hereditary (shadow_mono he i) hab h

omit [Tall.Scale] in
lemma remainder_integral (J : Retraction W) (x : Vec r) (h : integral x) :
    integral (((LinearMap.id : Vec r →ₗ[ℝ] Vec r) - J.P) x) :=
  h.sub (J.image x h).1

omit [Tall.Scale] in
lemma Opposite.Valid.entry_bound (h : P.Valid n D i) {x y : ZMod p}
    (hx : shadow D i x y) (j : Fin r) : |P.H (x,y) j| ≤ (2:ℝ)^n := by
  rw [← Real.norm_eq_abs]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mp (h.bound hx).1 j

#print axioms Opposite.Fractional.mono
#print axioms remainder_integral
#print axioms Opposite.Valid.entry_bound

end Cyclic.Orders.Joint.Response
end
