import OrdersRadixBlockCount

/-! Count the actual cumulative layers in the measured
family. Level one is cubic, level two quadratic and level three linear.
The fourth layer vanishes even for a nonempty family. -/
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
open ArrayLift (Layer)
variable {k l : ℕ}


variable [NeZero P] [NeZero p]

theorem block_layer_empty (D : M.Blocks a U B n j z) (hl : 3 < l) :
    blockLayer D l = 0 := by
  unfold blockLayer
  exact Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun t _ => empty_layer ((D i).block t) hl

theorem block_layer (D : M.Blocks a U B n j z) (hl : 1 ≤ l) :
    blockLayer D l ≤ r*U*blockCost a r B*n^(4-l) := by
  by_cases hk : l ≤ 3
  · rw [show 4-l = (3-l)+1 by omega]
    exact count_blocks
      (f:=fun i t => Fintype.card (Layer ((D i).block t).model.w l))
      (fun i t => ((D i).block t).layers l hl hk)
  rw [block_layer_empty D (by omega : 3 < l)]
  exact Nat.zero_le _

def Accounted (D : M.Blocks a U B n j z) : Prop :=
  blockDimension D ≤ r*U*blockCost a r B*n^3 ∧
    (∀ l, 1 ≤ l → blockLayer D l ≤ r*U*blockCost a r B*n^(4-l)) ∧
    ∀ l, 3 < l → blockLayer D l = 0

theorem blocks_accounted (D : M.Blocks a U B n j z) : Accounted D :=
  ⟨block_dimension D,fun _ => block_layer D,fun _ => block_layer_empty D⟩

#print axioms block_layer_empty
#print axioms block_layer
#print axioms blocks_accounted

end Cyclic.Orders.Joint.Radix
end
