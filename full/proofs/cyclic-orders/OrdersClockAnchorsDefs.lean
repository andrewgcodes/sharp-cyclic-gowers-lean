import OrdersCommonRate

/-! One quotient, three lists of clocks, and six supporting
sections on a common domain. The reference guarantee is a
bound on a subgroup of evaluations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Probe (Net allRelations tolerance allCorners)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost total bits)


namespace Return
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}

def localError (g H : ℕ) := (2:ℝ)^(g+(H+1)+1+1)

structure Anchored (Z : Return H m n l w g x j D F) (k A J K t b : ℕ) where
  W : Submodule ℝ (Vec Z.chosen.d)
  gap : Gap Z.chosen.U W (radius (g+(H+1)+1) k H)
  clocks : Z.chosen.Clocks W k
  E : Point (ZMod p) → Prop
  sub : ∀ z, E z → Z.chosen.D z
  dense : eps (K*t^b) ≤ pr E
  pair : clocks.Both A J K t b E
  a : Point (ZMod p)
  c : Point (ZMod p)
  corners : eps (probeCost K t b) ≤ pr (allCorners E a c)
  first : Z.chosen.D a
  second : Z.chosen.D c
  distinct : ∀ i, Board.label i c - Board.label i a ≠ 0
  images : ∀ i,
    let L := localError g H
    let R := tolerance H (A*t^b) L
    Net Z.chosen.U W (total J t b*(R+R)) (bits J K t b)
      (allRelations Z.chosen i c a L (pair.S i) (A*t^b))

variable {C L W G T b t A J K : ℕ}
  (Z : Return (t^b) (C*t^(b+1)) (C*t^b) (L*t^b) (W*t^b)
    (Scale.horizon T A*t^b) (draws b) G D F)

theorem space_bounds (ht : 2 ≤ t)
    (hd : draws b*(C*t^b+1)+1 ≤ 2^(t^b))
    (hp : 2^(T*t^b+1) ≤ p) :
    ∃ V, Gap Z.chosen.U V
        (radius (Scale.horizon T A*t^b+(t^b+1)+1) (T*t^b) (t^b)) ∧
      Nonempty (Z.chosen.Clocks V (T*t^b)) := by
  have hs := Scale.fits_clock T A (Nat.one_le_pow b t (by omega))
  exact Z.clocks hs.1 hp hs.2.1 hd

#print axioms space_bounds
end Return
end Cyclic.Orders.Joint.Response
end
