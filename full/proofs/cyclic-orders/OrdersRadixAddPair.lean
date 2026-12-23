import OrdersRadixAddClock

/-! The order of the two low coordinates is unchanged under
addition of triples. The first triple may be given in any real lift
of its three normalized clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}
open ArrayLift (Sample Depth Filtered realWord filtered_word reduce_clocks)
open Rebase (digit digit_cast digit_real)
variable {k : ℕ} {S : ι → Low p → ZMod P → ℂ}
open NearFour.Exact (center center_bound)
variable {X : Type} {d : ℕ}
variable [NeZero P] [NeZero p]


theorem pair_left (J : JointReadout k A L n S) (i : Fin 3)
    (s u : Point (ZMod p)) (t : Vec 3) (h : Nil.integral (t-tripleCenter s)) :
    J.model.EquivMod (pairChart J i (tripleCenter (s+u)))
      (J.model.mul (pairChart J i t) (pairChart J i (tripleCenter u))) := by
  have he : pairAt i (s+u) = pairAt i s + pairAt i u := map_add (pairProjection p i) s u
  simp only [pairChart,real_pair,he]
  exact low_left J (pairAt i s) (pairAt i u) (real_pair_integral i h)

theorem pair_zero (J : JointReadout k A L n S) (i : Fin 3) :
    pairChart J i (tripleCenter (0 : Point (ZMod p))) = 0 := by
  have he : pairAt i (0 : Point (ZMod p)) = 0 := map_zero (pairProjection p i)
  rw [pairChart,real_pair,he,Rebase.low_zero,low_chart_zero]

#print axioms pair_left
#print axioms pair_zero

end Cyclic.Orders.Joint.Radix
end
