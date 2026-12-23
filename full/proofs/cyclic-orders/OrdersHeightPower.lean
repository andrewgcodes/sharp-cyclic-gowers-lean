import OrdersHeightProduct

/-! Keep the full power of the prime in the product count.
Each direction pays a density loss and its own label cost,
with no dependence on the other completion sets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {α β V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] {D : Finset α} {L : ℝ}
variable {I Y : Type} [Fintype I] [AddCommGroup Y] [Module ℝ Y]
variable {p n s h A m : ℕ}


theorem count_power {a b : ℕ} (D : I → Finset α) (tag : I → α → β)
    (hd : ∀ i, p ≤ 2^a * (D i).card) (hc : ∀ i, ((D i).image (tag i)).card ≤ 2^b)
    (ht : (∏ i, (D i).card) ≤ (∏ i, ((D i).image (tag i)).card) * m) :
    p^Fintype.card I ≤ 2^((a+b)*Fintype.card I) * m := by
  have he := prod_le_prod' (s:=univ) (fun i _ => hd i)
  rw [prod_const,card_univ,prod_mul_distrib,prod_const,card_univ] at he
  have hl := prod_le_prod' (s:=univ) (fun i _ => hc i)
  rw [prod_const,card_univ] at hl
  refine he.trans ((Nat.mul_le_mul_left _ ht).trans ?_)
  rw [pow_mul,pow_add,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)

lemma direction_bits (hs : s ≤ h) (hw : h^2 ≤ m) :
    (A*n + A*n*h)*s ≤ 2*A*n*m := by
  have hh : h ≤ h^2 := Nat.le_self_pow (by decide) h
  have he : s+h*s ≤ m+m :=
    Nat.add_le_add (hs.trans (hh.trans hw))
      ((Nat.mul_le_mul_left h hs).trans (by rw [← sq]; exact hw))
  calc
    _ = A*n*(s+h*s) := by ring
    _ ≤ A*n*(m+m) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

theorem sheet_bits {S : Response.Sheet p} (hs : s ≤ oppositeWidth S)
    (hw : width S ≤ m) : (A*n + A*n*oppositeWidth S)*s ≤ 2*A*n*m :=
  direction_bits hs ((Nat.le_add_left ((oppositeWidth S)^2) _).trans hw)

#print axioms count_power
#print axioms direction_bits
#print axioms sheet_bits

end Cyclic.Orders.Joint.Height
end
