import OrdersCapacityPadding

/-! The ratio bound is independent of the modulus even when
the input rank is strictly smaller than the number of hidden
columns. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}
open Module
variable (A : Chart.Data n K C Z) {d : Fin 3 → ℕ} {m l R J : ℕ}

theorem ratio (hz : Lifts n Z) (hc : C^9 ≤ 2^l)
    (x : Fin 3 → I → ZMod p) (ok : Fin 3 → I → Prop)
    (y : ∀ j, I → Coeff (d j)) (hy : ∀ j a i, (y j a i).natAbs ≤ 2^m)
    (L : ∀ j, ((i : Fin 3) → Block r (d i)) →+ (Fin (d j) → ℚ))
    (T : ∀ j, Supply (tupleTerms A x ok y) (y j) (L j) (pure L j) p (2^R) J) :
    ∃ S : Finset (I → ℤ), (∀ w ∈ S, cost w ≤ 3*((∑ i, d i)*J)) ∧
      Set.InjOn (eval (tupleTerms A x ok y)) (S : Set (I → ℤ)) ∧
      ∀ W : Finset (I → ℤ), (∀ w ∈ W, cost w ≤ 2^H) →
        (W.image (eval (tupleTerms A x ok y))).card ≤
          S.card * 2^((R+columnCost r n (H+m) l)*(∑ i, d i)) := by
  obtain ⟨S,hS,hi,hp⟩ := padding T
  rw [Fintype.card_fin] at hS
  refine ⟨S,hS,hi,?_⟩
  intro W hW
  let a := ∑ i, dimension (y i)
  let e := columnCost r n (H+m) l
  have h : a ≤ ∑ i, d i := sum_le_sum fun i _ => dimension_le (y i)
  apply (tuple_upper A hz hc x ok y hy W hW).trans
  change (p*2^e)^a ≤ S.card*2^((R+e)*(∑ i, d i))
  rw [mul_pow]
  refine le_trans (Nat.mul_le_mul_right _ hp) ?_
  rw [mul_comm _ S.card,mul_assoc,← mul_pow,← pow_add,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h))

#print axioms ratio
end Cyclic.Orders.Joint.Capacity
end
