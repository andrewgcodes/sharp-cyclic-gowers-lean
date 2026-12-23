import OrdersRadixLowKernel

/-! The two entries come from the ordered complementary coordinates
used in the arithmetic measurement. All these projections share
a single centered vector of length three. -/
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


def pairSlot (i : Fin 3) : Fin 2 → Fin 3 :=
  ![![(1:Fin 3),2],![0,2],![0,1]] i

def tripleVec {E : Type} (s : Point E) : Fin 3 → E := ![s.1,s.2.1,s.2.2]

theorem pair_coordinate (i : Fin 3) (s : Point (ZMod p)) (l : Fin 2) :
    pairAt i s l = tripleVec s (pairSlot i l) := by
  fin_cases i <;> fin_cases l <;> rfl

def pairProjection (p : ℕ) (i : Fin 3) : Point (ZMod p) →+ Low p where
  toFun := pairAt i
  map_zero' := by funext l; fin_cases i <;> fin_cases l <;> rfl
  map_add' := by
    intro s t
    funext l
    fin_cases i <;> fin_cases l <;> rfl

def tripleCenter (s : Point (ZMod p)) : Vec 3 := fun i => center (tripleVec s i)

def realPair (i : Fin 3) (t : Vec 3) : Vec 2 := fun l => t (pairSlot i l)

theorem triple_bound (s : Point (ZMod p)) : ‖tripleCenter s‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact center_bound _

theorem real_pair (i : Fin 3) (s : Point (ZMod p)) :
    realPair i (tripleCenter s) = Rebase.low (pairAt i s) := by
  funext l
  simp only [realPair,tripleCenter,Rebase.low,pair_coordinate]

#print axioms pair_coordinate
#print axioms pairProjection
#print axioms triple_bound
#print axioms real_pair

end Cyclic.Orders.Joint.Radix
end
