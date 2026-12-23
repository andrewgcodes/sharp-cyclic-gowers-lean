import OrdersPolarTable

/-! Fix the common data used by every subsequent
comparison on the new heavy graph. The external term
uses only the original rounded generators. -/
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
open Reclose (Retraction enlarged insertTop)
open NearFour.Exact (Tracks)
open NearFour.Exact.Periods (dot)
open Polarize (letters opened external opening)
variable {S} {A B t m : ℕ} {K : ∀ j, Submodule ℝ (Vec (S.newWidth j))}
    {R : ∀ j, Retraction (K j)} {ω : Fin m → Vec (S.q+S.width)}
    {ξ : Point (ZMod p) → ZMod p}
open Tall (labelExp wordExp)
open Gowers
open Gowers.Glue (unit)
open Cyclic.Orders.Flag (phase der X)
open Polarize (active withClock diagonalCost transfer_triple)
variable [Tall.Scale] {C L : ℕ}
open Polarize (outerWord outer_bounds outer_track)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℝ}


structure MeasuredGraph (f : ZMod p → ℝ) (A B C L t : ℕ) where
  D : Point (ZMod p) → Prop
  S : Sheet p
  m : ℕ
  K : ∀ i, Submodule ℝ (Vec (S.newWidth i))
  R : ∀ i, Retraction (K i)
  H : S.Expansions K R B t D
  b : Vec (S.q+S.width+m)
  u : X p 3
  v : Fin (copiesDiag 3) → ZMod p
  T : X p 3 → Prop
  ζ : X p 3 → ZMod p
  bounded : S.Bounded D (L*t^labelExp) (L*t^wordExp) (L*t^(2*labelExp+2)) (L*t^(3*labelExp))
  ordinary : S.Ordinary D
  width : S.q+S.width+m ≤ C*t^(2*labelExp+2)
  density : eps (diagonalCost 3*(measurementCost A B C L*t^labelExp)) ≤ pr T
  mask : ∀ x, T x → active (D ∘ (toSteps p).symm) u v (commonSlope 3) x
  heavy : ∀ x, T x → eps (diagonalCost 3*(measurementCost A B C L*t^labelExp)) ≤
    ‖hat (der (fun y => (f y:ℂ)) x) (ζ x)‖
  measured : ∀ x, T x →
    Tracks (letters p b) (0 : Fin 0 → ZMod p)
      (2^(diagonalCost 3*(measurementCost A B C L*t^labelExp)))
      (phase (S.openedAt H b ∘ (toSteps p).symm) u v (commonSlope 3) x)
      (ζ x - external p (S.ratio • S.V) (outerWord S u v (commonSlope 3) x))

theorem MeasuredGraph.external_bounds (G : MeasuredGraph f A B C L t) :
    (∀ x j, (outerWord G.S G.u G.v (commonSlope 3) x j).natAbs ≤ 2^(L*t^labelExp+9)) ∧
    (Cube.values (outerWord G.S G.u G.v (commonSlope 3))).card ≤ 2^((L*t^labelExp)^2*288) :=
  outer_bounds G.bounded G.u G.v (commonSlope 3)

#print axioms MeasuredGraph.external_bounds

end Cyclic.Orders.Joint.Response
end
