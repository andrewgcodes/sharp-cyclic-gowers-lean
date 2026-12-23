import OrdersRadixMeasurementBlocks

/-! One common spatial tolerance suffices for every measured
projection. The rate depends on the scale constants fixed before
choosing either modulus. -/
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


def spatialRate (a r B : ℕ) := blockRate a r B + (density a r + 14)

lemma spatial_budget (a r B : ℕ) (hn : 1 ≤ n) :
    (2:ℝ)^(blockRate a r B*n) * eps (spatialRate a r B*n) ≤
      eps (tolerance (density a r*n) (n+10)) := by
  refine le_trans (le_of_eq ?_) (tolerance_bound a r hn)
  rw [spatialRate,add_mul]
  unfold eps
  rw [pow_add]
  field_simp

def BlocksNear [NeZero P] [NeZero p] (D : M.Blocks a U B n j z)
    (axis : Fin r → Fin 3) (s t : Point (ZMod p)) :=
  ∀ i l, gapAt ((D i).block l) (pairAt (axis i) s) (pairAt (axis i) t) ≤
    eps (spatialRate a r B*n)

theorem samples_of_near [Fact (Nat.Prime P)] [NeZero p] {s t : Point (ZMod p)}
    {D : M.Blocks a U B n j z} (hn : 1 ≤ n) (h : BlocksNear D axis s t) :
    ∀ u, M.close a n j axis z s t u := by
  rintro ⟨i,u⟩
  have hi : (D i).Near (pairAt (axis i) s) (pairAt (axis i) t)
      (eps (tolerance (density a r*n) (n+10))) := by
    intro l
    exact (mul_le_mul_of_nonneg_left (h i l) (by positivity)).trans
      (spatial_budget a r B hn)
  simpa only [Measurements.close,Measurements.input,Measurements.shifts,sub_eq_add_neg]
    using (D i).samples hi u

#print axioms spatial_budget
#print axioms samples_of_near

end Cyclic.Orders.Joint.Radix
end
