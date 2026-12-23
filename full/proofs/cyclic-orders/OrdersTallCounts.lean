import OrdersTallRetention

/-! Uniform bounds at small parameter values
follow by counting multiplicities in the original finite
cover, regardless of the number of tests. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Halve
open NearFour.Exact.Halve.Rates
variable [Scale] {A t m J H C s B : ℕ}


variable {G : Type} [AddCommGroup G] {X Y : Set G}

lemma count_charge (hs : 2 ≤ s) (hJ : 2^J ≤ s) (hc : 1 ≤ C) :
    (s^wordExp+1)*2^J ≤ C*s^entropyExp := by
  have hp : 1 ≤ s^wordExp := Nat.pow_pos (by omega)
  calc
    _ ≤ (s^wordExp+s^wordExp)*s := Nat.mul_le_mul (Nat.add_le_add_left hp _) hJ
    _ = 2*s^(wordExp+1) := by rw [pow_succ];ring
    _ ≤ s*s^(wordExp+1) := Nat.mul_le_mul_right _ hs
    _ = s^(wordExp+1+1) := (pow_succ' _ _).symm
    _ ≤ s^entropyExp := Nat.pow_le_pow_right (by omega)
      (by have := label_lower;unfold entropyExp;omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hc

lemma raise_cover (ha : SymmZero X) (hv : SymmZero Y) (hc : 1 ≤ C)
    (h : HalvingCover (sums (2^(t^wordExp)) X) Y (C*t^entropyExp)) (hs : 2 ≤ s)
    (hlarge : t = s ∨ 2^(C*t^entropyExp) ≤ s) :
    HalvingCover (sums (2^(s^wordExp)) X) (sums (2^(s^wordExp)) Y) (C*s^entropyExp) := by
  rcases hlarge with rfl|hJ
  · exact h.mono Set.Subset.rfl (sums_single hv.1 Nat.one_le_two_pow) le_rfl
  exact (counts_cover (h.mono (sums_single ha.1 Nat.one_le_two_pow)
    Set.Subset.rfl le_rfl) (s^wordExp)).mono Set.Subset.rfl Set.Subset.rfl (count_charge hs hJ hc)

#print axioms raise_cover

end Cyclic.Orders.Joint.Tall
end
