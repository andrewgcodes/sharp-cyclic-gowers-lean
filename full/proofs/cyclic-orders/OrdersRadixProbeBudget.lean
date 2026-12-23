import OrdersRadixPhasePair

/-! Select the length and tolerances before the high
prime. The sample count grows linearly in the number of
requests and quadratically in the inverse accuracy. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Crossing (probe probe_mse accurate)
open NearFour.Sweep (Seed site)
variable {I X : Type} [Fintype I] [Fintype X] {T : ℕ} {ε δ : ℝ}
open Rebase (Low)
open Sharp (eps)
variable {n K : ℕ} {D R : Low p → Prop} {β : Low p → ZMod P} {W : Low p → ZMod P → ℂ}
  {A : Low p → ℂ}
variable {lam₀ γ : ℝ} {z : Seed P} {ξ ξ' u u' : ZMod P}
open NearFour.Phase (bin bin_lt bin_mem)
variable {m : ℕ}
variable {l q j : ℕ} {a b : ℂ} {f g : ZMod P → ℂ}


def cost (j m : ℕ) := j + 2*m + 12

def length (j m : ℕ) := 2^cost j m

lemma length_pos (j m : ℕ) : 0 < length j m := by unfold length; positivity

lemma length_budget (hj : Fintype.card I ≤ 2^j) (m : ℕ) :
    32*(Fintype.card I : ℝ) ≤ length j m * (1/100*eps m^2) := by
  have hj' : (Fintype.card I : ℝ) ≤ 2^j := by exact_mod_cast hj
  refine (mul_le_mul_of_nonneg_left hj' (by norm_num : (0:ℝ) ≤ 32)).trans ?_
  rw [length,Nat.cast_pow,Nat.cast_ofNat,cost,pow_add,pow_add (2:ℝ) j,
    Nat.mul_comm 2 m,pow_mul,eps]
  have he : (2:ℝ)^j * (2^m)^2 * 2^12 * (1/100*(1/2^m)^2) = (4096/100)*2^j := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma length_error (j m : ℕ) : (length j m : ℝ)*eps (cost j m + m) = eps m := by
  rw [length,Nat.cast_pow,Nat.cast_ofNat,eps,eps,pow_add]
  field_simp

#print axioms length_pos
#print axioms length_budget
#print axioms length_error

end Cyclic.Orders.Joint.Radix
end
