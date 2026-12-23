import OrdersCapacityBasis

/-! The number of choices of the entire block is controlled by
the single-column count raised only to the row rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ}

def liftRow (v : Coeff d) : Fin d → ℚ := fun i => v i

lemma determined {W : Submodule ℚ (Fin d → ℚ)} {S : Finset (Fin d)}
    (hs : Determines W S) {A B : Block r d}
    (ha : ∀ i, liftRow (A i) ∈ W) (hb : ∀ i, liftRow (B i) ∈ W)
    (h : ∀ i ∈ S, column A i = column B i) : A = B := by
  funext i
  have he : liftRow (A i) = liftRow (B i) := by
    apply sub_eq_zero.mp
    apply hs _ (W.sub_mem (ha i) (hb i))
    intro j hj
    rw [Pi.sub_apply,sub_eq_zero]
    exact congrArg (Int.cast : ℤ → ℚ) (congrFun (h j hj) i)
  exact funext fun j => Int.cast_injective (α:=ℚ) (congrFun he j)

theorem matrix_count (W : Submodule ℚ (Fin d → ℚ)) (T : Finset (Row r))
    (S : Finset (Block r d)) (hw : ∀ A ∈ S, ∀ i, liftRow (A i) ∈ W)
    (hT : ∀ A ∈ S, ∀ i, column A i ∈ T) (h : 1 ≤ T.card) :
    S.card ≤ T.card ^ finrank ℚ W := by
  obtain ⟨U,hu,hd⟩ := axes W
  let f := fun (A : S) (i : U) => (⟨column A.val i.val,hT _ A.property i⟩ : T)
  have hi : Function.Injective f := fun a b e => Subtype.ext
    (determined hd (hw _ a.property) (hw _ b.property) (fun i hi =>
      congrArg Subtype.val (congrFun e ⟨i,hi⟩)))
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fun,Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right h hu)

#print axioms matrix_count
end Cyclic.Orders.Joint.Capacity
end
