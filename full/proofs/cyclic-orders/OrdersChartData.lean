import OrdersChartDigits

/-! A common lattice chart with the primal and dual identities
and the two-scale split. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
variable [NeZero p] {Z : ZMod p → Vec r}

structure Data (n K C : ℕ) (Z : ZMod p → Vec r) where
  χ : Fin r → ZMod p
  graph_lift : ∀ x, (x,Z x) ∈ graph χ
  axis : Fin r → Vec r
  move : Fin r → ZMod p
  step : ∀ i, (move i,axis i) ∈ graph χ
  dual : Vec r →ₗ[ℝ] Vec r
  coord : ∀ x ∈ ShortGrid.lattice χ, ∀ i, ∃ m : ℤ, dual x i = m
  spanning : ∀ x, x = ∑ i, dual x i • axis i
  pos : ∀ i, 0 < ‖axis i‖
  cost : ∀ i x, |dual x i| * ‖axis i‖ ≤ (2:ℝ)^(3*r) * ‖x‖
  basis : ∀ i j, dual (axis j) i = if i = j then 1 else 0
  parts : Digits n K C Z axis dual

open ShortGrid in
theorem chart (hK : 2 ≤ K) (hC : K^7 ≤ C) (hn : 2^n ≤ K) (hz : Lifts n Z) :
    Nonempty (Data n K C Z) := by
  obtain ⟨χ,hχ⟩ := graph_lifts hz
  obtain ⟨b,D,hb,hd,he,hp,hb',hdual⟩ :=
    NearFour.reduced_full (lattice χ) (finite_ball χ) (ShortGrid.full χ)
      (show Module.finrank ℝ (Vec r) = r by rw [Module.finrank_pi,Fintype.card_fin])
  choose g hg using fun i => mem_lattice.mp (hb i)
  obtain ⟨q⟩ := Chart.digits hK hC hn hz
    (fun x => hd _ (mem_lattice.mpr ⟨x,hχ x⟩)) he hp hb'
  exact ⟨⟨χ,hχ,b,g,hg,D,hd,he,hp,hb',hdual,q⟩⟩

namespace Data
variable (A : Data n K C Z)

def coarse := A.parts.coarse
def fine := A.parts.finePart
def vec : Coeff r →+ Vec r := combine (fun i => col C (A.axis i))
def clock : Coeff r →+ ZMod p := combine (walk C A.axis A.move)

theorem difference (x y : ZMod p) (he : A.coarse x = A.coarse y) :
    Z x - Z y = A.vec (A.fine x - A.fine y) := by
  rw [A.parts.eq x,A.parts.eq y,show A.parts.coarse x = A.parts.coarse y from he,add_sub_add_left_eq_sub,map_sub]
  rfl

theorem reads (x : ZMod p) (i : Fin r) :
    A.dual (Z x) i = (A.coarse x i:ℝ) + A.fine x i := by
  rw [coarse,fine,A.parts.readout,A.parts.long,LinearMap.sub_apply,Pi.sub_apply,
    sub_add_cancel]

#print axioms difference
end Data
#print axioms chart
end Cyclic.Orders.Joint.Chart
end
