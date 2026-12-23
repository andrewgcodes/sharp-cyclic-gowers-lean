import OrdersRadixPrepare

/-! Fix all density exponents by recursion before the
moduli and before any choices of dense sets or measurements. -/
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


def fee (a : ℕ) := Classical.choose (prepare a)

def density (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => fee (density a i) + density a i + 1

lemma fee_pos (a : ℕ) : 1 ≤ fee a := (Classical.choose_spec (prepare a)).1

lemma density_mono (a : ℕ) : Monotone (density a) :=
  monotone_nat_of_le_succ fun i => by
    rw [density]
    omega

lemma fee_bound (a : ℕ) (i : Fin r) : fee (density a i.val) + 1 ≤ density a r := by
  have h := density_mono a (show i.val+1 ≤ r from i.isLt)
  rw [density] at h
  omega

lemma amplitude_bits (a : ℕ) (i : Fin r) (hn : 1 ≤ n) :
    fee (density a i.val)*n + 1 ≤ density a r*n := by
  have h := Nat.mul_le_mul_right n (fee_bound a i)
  rw [add_mul,one_mul] at h
  omega

#print axioms fee_pos
#print axioms density_mono
#print axioms fee_bound
#print axioms amplitude_bits

end Cyclic.Orders.Joint.Radix
end
