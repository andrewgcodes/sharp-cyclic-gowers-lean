import OrdersNearFourDefs
import U3DenomPlaces

/-! Use a fixed number of signed digits at each moderate coordinate.
There is no restriction on the set of input words. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Pivot
open Finset U3.Denom
open scoped Classical BigOperators
set_option autoImplicit false
variable {b l A t : ℕ}

def signed (b i : ℕ) (z : ℤ) := z.sign * digit b i z.natAbs

lemma signed_bound (hb : 0 < b) (i : ℕ) (z : ℤ) : (signed b i z).natAbs ≤ b := by
  rw [signed,Int.natAbs_mul]
  have h : z.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split <;> omega
  exact (Nat.mul_le_mul h (digit_bound _ hb _ _).le).trans_eq (one_mul _)

lemma recombine (z : ℤ) (h : z.natAbs < b^l) :
    ∑ i : Fin l, (b:ℝ)^i.val * (signed b i.val z : ℝ) = z := by
  have hi : ∑ i : Fin l, (b:ℤ)^i.val * signed b i.val z = z := by
    simp only [signed,mul_left_comm _ z.sign,← mul_sum]
    rw [digits_sum h,Int.sign_mul_natAbs]
  exact_mod_cast hi

theorem split_box {I : Type} [Fintype I] (b l : ℕ) (hb : 0 < b) (U : I → ℝ) :
    ∃ W : Vec (Fintype.card I * l), ∀ z : I → ℤ, (∀ i, (z i).natAbs < b^l) →
      ∃ w : Fin (Fintype.card I * l) → ℤ, (∀ j, (w j).natAbs ≤ b) ∧
        ∑ i, U i * (z i:ℝ) = ∑ j, W j * (w j:ℝ) := by
  let E : I × Fin l ≃ Fin (Fintype.card I * l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  let c (a : I × Fin l) := U a.1 * (b:ℝ)^a.2.val
  refine ⟨c ∘ E.symm,?_⟩
  intro z hz
  let q (a : I × Fin l) := signed b a.2.val (z a.1)
  refine ⟨q ∘ E.symm,fun _ => signed_bound hb _ _,?_⟩
  calc
    _ = ∑ a : I × Fin l, c a * (q a : ℝ) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [c,q,mul_assoc,← mul_sum,recombine _ (hz i)]
    _ = _ := (Fintype.sum_equiv E.symm _ _ (fun _ => rfl)).symm

theorem moderate_split {I : Type} [Fintype I] (ht : 2 ≤ t)
    (hI : Fintype.card I ≤ 2*A*t^9) (U : I → ℝ) :
    ∃ l ≤ 2*A*(A+1)*t^10, ∃ W : Vec l,
      ∀ z : I → ℤ, (∀ i, (z i).natAbs ≤ 2^(A*t^9+1)) →
      ∃ w : Fin l → ℤ, (∀ j, (w j).natAbs ≤ 2^(t^8)) ∧
        ∑ i, U i * (z i:ℝ) = ∑ j, W j * (w j:ℝ) := by
  obtain ⟨W,hW⟩ := split_box (2^(t^8)) ((A+1)*t) (by positivity) U
  refine ⟨_,(Nat.mul_le_mul_right _ hI).trans_eq (by ring),W,?_⟩
  intro z hz
  apply hW z
  intro i
  refine (hz i).trans_lt ?_
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have h : 1 < t^9 := one_lt_pow₀ (by omega) (by decide)
  rw [show t^8*((A+1)*t) = A*t^9 + t^9 by ring]
  omega

lemma floor_bound {x : ℝ} {n : ℕ} (h : |x| ≤ 2^n) :
    (⌊x⌋ : ℤ).natAbs ≤ 2^(n+1) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)
  have he : |(⌊x⌋:ℝ)| ≤ 2^(n+1) := by
    rw [pow_succ,abs_le]
    rw [abs_le] at h
    constructor <;> linarith
  rw [← Int.cast_abs,Int.abs_eq_natAbs] at he
  exact_mod_cast he

#print axioms split_box
#print axioms moderate_split
#print axioms floor_bound
end Cyclic.Orders.NearFour.Exact.Pivot
end
