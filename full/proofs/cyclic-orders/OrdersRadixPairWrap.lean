import OrdersRadixLowWrap

/-! Apply the integer correction to just the two projected
positions. Each endpoint of a distance comparison may use its own
lift of the triple, even at a seam. -/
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


lemma real_pair_integral (i : Fin 3) {s : Point (ZMod p)} {t : Vec 3}
    (h : Nil.integral (t-tripleCenter s)) :
    Nil.integral (realPair i t - Rebase.low (pairAt i s)) := by
  rw [← real_pair]
  exact fun l => h (pairSlot i l)

variable [NeZero P] [NeZero p]

theorem pair_wrap (J : JointReadout k A L n S) (i : Fin 3) {s : Point (ZMod p)}
    {t : Vec 3} (h : Nil.integral (t-tripleCenter s)) :
    J.model.EquivMod (pairChart J i (tripleCenter s)) (pairChart J i t) := by
  rw [pairChart,pairChart,real_pair]
  exact low_wrap J (pairAt i s) (real_pair_integral i h)

theorem pair_wrapped_distance (J : JointReadout k A L n S) (i : Fin 3)
    {s s' : Point (ZMod p)} {t t' : Vec 3}
    (h : Nil.integral (t-tripleCenter s)) (h' : Nil.integral (t'-tripleCenter s')) :
    gapAt J (pairAt i s) (pairAt i s') =
      J.model.dist (pairChart J i t) (pairChart J i t') :=
  (pair_distance J i s s').trans
    (J.model.dist_congr (pair_wrap J i h) (pair_wrap J i h'))

#print axioms real_pair_integral
#print axioms pair_wrap
#print axioms pair_wrapped_distance

end Cyclic.Orders.Joint.Radix
end
