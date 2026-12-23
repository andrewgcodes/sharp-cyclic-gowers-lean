import OrdersRecloseParseval

/-! Choose a power scale covering the incoming
dyadic exponent while keeping its size within a constant
factor. The constant can absorb any fixed lower cutoff. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis S_axis)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {p n d : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p 3 → Prop} {ξ : X p 3 → ZMod p}


lemma power_scale (b n₀ : ℕ) (hb : 3 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : ℕ, 2 ≤ t ∧ n₀ ≤ t ∧ n ≤ t^b ∧ t^b ≤ ((n₀+2)^b+2^b)*n := by
  have h : ∃ t : ℕ, n ≤ t^b := ⟨n,Nat.le_self_pow (by omega) _⟩
  let u := Nat.find h
  have hu : n ≤ u^b := Nat.find_spec h
  rw [add_mul]
  by_cases hs : u ≤ n₀+2
  · refine ⟨n₀+2,by omega,by omega,hu.trans (Nat.pow_le_pow_left hs _),?_⟩
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < n)).trans (Nat.le_add_right _ _)
  have ht : u-1 < u := by omega
  have hi : (u-1)^b ≤ n := (lt_of_not_ge (Nat.find_min h ht)).le
  refine ⟨u,by omega,by omega,hu,?_⟩
  apply le_trans _ (Nat.le_add_left _ _)
  calc
    _ ≤ (2*(u-1))^b := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ hi

#print axioms power_scale

end Cyclic.Orders.Joint.Response
end
