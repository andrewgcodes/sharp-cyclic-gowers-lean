import OrdersCapacitySigned

/-! Count all three blocks together. The product bound can
lose independence across roles. Its power of the modulus
is the sum of the three actual ranks. -/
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
variable (A : Chart.Data n K C Z) {d : Fin 3 → ℕ} {m l : ℕ}

def tupleTerms (x : Fin 3 → I → ZMod p) (ok : Fin 3 → I → Prop)
    (y : ∀ j, I → Coeff (d j)) (a : I) (j : Fin 3) :=
  vectorTerms A (x j) (ok j) (y j) a

theorem tuple_sum (x : Fin 3 → I → ZMod p) (ok : Fin 3 → I → Prop)
    (y : ∀ j, I → Coeff (d j)) (w : I → ℤ) (j : Fin 3) :
    eval (tupleTerms A x ok y) w j = eval (vectorTerms A (x j) (ok j) (y j)) w := by
  simp only [eval,Finset.sum_apply,Pi.smul_apply,tupleTerms]

theorem tuple_upper (hz : Lifts n Z) (hc : C^9 ≤ 2^l)
    (x : Fin 3 → I → ZMod p) (ok : Fin 3 → I → Prop)
    (y : ∀ j, I → Coeff (d j)) (hy : ∀ j a i, (y j a i).natAbs ≤ 2^m)
    (S : Finset (I → ℤ)) (hs : ∀ w ∈ S, cost w ≤ 2^H) :
    (S.image (eval (tupleTerms A x ok y))).card ≤
      (p*2^columnCost r n (H+m) l) ^
      (∑ j, finrank ℚ (Submodule.span ℚ (Set.range (liftRow ∘ y j)))) := by
  let T := fun j => S.image (eval (vectorTerms A (x j) (ok j) (y j)))
  have h : S.image (eval (tupleTerms A x ok y)) ⊆ Fintype.piFinset T := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact Fintype.mem_piFinset.mpr fun j => mem_image.mpr ⟨w,hw,(tuple_sum A x ok y w j).symm⟩
  apply (card_le_card h).trans
  rw [Fintype.card_piFinset,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun j _ => upper A hz hc (x j) (ok j) (y j) (hy j) S hs)

#print axioms tuple_upper
end Cyclic.Orders.Joint.Capacity
end
