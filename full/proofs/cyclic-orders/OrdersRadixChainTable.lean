import OrdersRadixNamePricing

/-! Index each row by its own list of scales. The number
of measurements is the sum of the individual depths plus
one per row, even if the largest depth is exceptional. -/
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
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}


structure Table (p n : ℕ) where
  rows : ℕ
  depth : Fin rows → ℕ
  val : Low p → Fin rows → ℝ

namespace Table
variable (H : Table p n)

def bound (i : Fin H.rows) : ℝ := ((2:ℝ)^n)^(H.depth i)

abbrev Scales := Σ i : Fin H.rows, Fin (H.depth i + 1)

def width := Fintype.card H.Scales

def number : H.Scales ≃ Fin H.width := Fintype.equivFin _

def atScale (z : Low p) (t : H.Scales) :=
  ((2:ℝ)^n)^t.2.val * (H.val z t.1 / H.bound t.1)

def targets (z : Low p) (j : Fin H.width) := H.atScale z (H.number.symm j)

def chain (i : Fin H.rows) (j : ℕ) : Fin H.width :=
  H.number ⟨i,⟨min j (H.depth i),Nat.lt_succ_of_le (min_le_right _ _)⟩⟩

end Table

variable (H : Table p n)

lemma Table.width_eq : H.width = ∑ i, (H.depth i+1) := by
  simp only [Table.width,Table.Scales,Fintype.card_sigma,Fintype.card_fin]

lemma Table.bound_pos (i : Fin H.rows) : 0 < H.bound i := by
  unfold Table.bound
  positivity

theorem Table.chain_eq (z : Low p) (i : Fin H.rows) {j : ℕ} (hj : j ≤ H.depth i) :
    H.targets z (H.chain i j) = ((2:ℝ)^n)^j * (H.val z i / H.bound i) := by
  rw [Table.targets,Table.chain,Equiv.symm_apply_apply]
  change ((2:ℝ)^n)^(min j (H.depth i)) * (H.val z i / H.bound i) = _
  rw [min_eq_left hj]

#print axioms Table.width_eq
#print axioms Table.bound_pos
#print axioms Table.chain_eq

end Cyclic.Orders.Joint.Radix
end
