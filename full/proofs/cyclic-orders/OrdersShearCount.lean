import OrdersShearFaces

/-! A bounded number of terms per subset is enough to
retain the degree at each layer. At the top there is only
the constant monomial, including at zero width. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}


lemma faces_all (k r i : ℕ) : Fintype.card (Faces k r i) ≤ (r+1)^k := by
  have hi : Function.Injective (fun x : Faces k r i => x.val) := Subtype.val_injective
  simpa only [Address,Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

lemma faces_above (h : k < i) (r : ℕ) : Fintype.card (Faces k r i) = 0 := by
  let _ : IsEmpty (Faces k r i) := ⟨fun a => (not_le.mpr h) (a.property.trans (blanks_le _))⟩
  exact Fintype.card_eq_zero

theorem faces_top (k r : ℕ) : Fintype.card (Faces k r k) ≤ 1 := by
  induction k with
  | zero => simpa using faces_all 0 r 0
  | succ k ih =>
    have h := faces_step k r k
    rw [faces_above (Nat.lt_succ_self k) r,mul_zero,add_zero] at h
    exact h.trans ih

theorem faces_bound (k r i : ℕ) :
    Fintype.card (Faces k r i) ≤ 2^k * (r+1)^(k-i) := by
  induction k generalizing i with
  | zero => simpa using faces_all 0 r i
  | succ k ih =>
    cases i with
    | zero =>
      rw [Nat.sub_zero]
      exact (faces_all _ _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      have ht : r * Fintype.card (Faces k r (i+1)) ≤ 2^k * (r+1)^(k-i) := by
        by_cases h : i < k
        · calc
            _ ≤ (r+1) * (2^k * (r+1)^(k-(i+1))) :=
              Nat.mul_le_mul (Nat.le_succ _) (ih _)
            _ = _ := by
              rw [show k-i = k-(i+1)+1 by omega,pow_succ (r+1) (k-(i+1))]
              ring
        rw [faces_above (by omega : k < i+1) r,mul_zero]
        exact Nat.zero_le _
      refine (faces_step k r i).trans ((Nat.add_le_add (ih i) ht).trans_eq ?_)
      rw [pow_succ (2:ℕ) k]
      ring

#print axioms faces_all
#print axioms faces_above
#print axioms faces_top
#print axioms faces_bound

end Cyclic.Orders.Joint.Shear
end
