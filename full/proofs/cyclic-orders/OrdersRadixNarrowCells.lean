import OrdersRadixCalibratePair
import OrdersReturnProb

/-! The original clock partitions each axis into eight
parts. Standard representatives in one part have difference
at most one eighth of a turn, without a wrap. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}


variable [NeZero p]

def cell (x : Low p) : Fin 2 → Arc 0 := fun i => arc 0 (time (x i))

lemma same_eighth {x y : ZMod p} (h : arc 0 (time x) = arc 0 (time y)) :
    |center (x-y)| ≤ 1/8 := by
  have he : bin 8 (time x) = bin 8 (time y) := by
    have hh : bin ((2:ℝ)^(0+3)) (time x) = bin ((2:ℝ)^(0+3)) (time y) := congrArg Fin.val h
    norm_num at hh
    exact hh
  have hx := bin_mem (by norm_num : (0:ℝ) < 8) (time x)
  have hy := bin_mem (by norm_num : (0:ℝ) < 8) (time y)
  rw [he,Int.fract_eq_self.mpr (time_range x)] at hx
  rw [Int.fract_eq_self.mpr (time_range y)] at hy
  have hd : |time x-time y| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : ZMod.toAddCircle (x-y) = ((time x-time y:ℝ) : UnitAddCircle) := by
    rw [map_sub,AddCircle.coe_sub,ZMod.toAddCircle_apply,ZMod.toAddCircle_apply]
    rfl
  rw [NearFour.Exact.center_unique ht (hd.trans_lt (by norm_num))]
  exact hd

theorem narrow_sub {x y : Low p} (h : cell x = cell y) : Narrow (x-y) :=
  fun i => same_eighth (congrFun h i)

def cellName (x : Low p) : Fin (2^6) :=
  Fintype.equivFinOfCardEq (α:=Fin 2 → Arc 0)
    (by rw [Fintype.card_fun,Fintype.card_fin]; norm_num [Arc]) (cell x)

theorem narrow_of_name {x y : Low p} (h : cellName x = cellName y) : Narrow (x-y) := by
  unfold cellName at h
  exact narrow_sub (Equiv.injective _ h)

#print axioms same_eighth
#print axioms narrow_sub
#print axioms narrow_of_name

end Cyclic.Orders.Joint.Radix
end
