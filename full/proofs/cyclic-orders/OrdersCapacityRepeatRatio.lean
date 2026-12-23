import OrdersCapacityRepeated

/-! Cancel the power of the modulus on the same family used
by every input test. -/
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
variable {m k l : ℕ} {d : Fin 3 → ℕ}
    {x : Fin 3 → I → ZMod p} {ok : Fin 3 → I → Prop} {y : ∀ j, I → Coeff (d j)}
    (A : Chart.Data n K C Z)

theorem repeated_ratio (hz : Lifts n Z) (hc : C^9 ≤ 2^l) (h : ∃ i, A.χ i = 1)
    (hy : ∀ j i a, (y j i a).natAbs ≤ 2^m)
    (hr : ∀ j i, y j i ≠ 0 → repeats x ok y k j (y j i)) :
    ∃ S : Finset (I → ℤ), (∀ w ∈ S, cost w ≤ 3*((∑ i, d i)*2)) ∧
      Set.InjOn (eval (tupleTerms A x ok y)) (S : Set (I → ℤ)) ∧
      ∀ W : Finset (I → ℤ), (∀ w ∈ W, cost w ≤ 2^H) →
        (W.image (eval (tupleTerms A x ok y))).card ≤
          S.card * 2^((k+price d m+columnCost r n (H+m) l)*(∑ i, d i)) := by
  have hh (j) := supply (Nat.one_le_pow _ _ (by decide)) (y j)
    (fun i hi => isolate A h hy j _ (hr j i hi))
  exact ratio A hz hc x ok y hy (readout A) (fun j => Classical.choice (hh j))

#print axioms repeated_ratio
end Cyclic.Orders.Joint.Capacity
end
