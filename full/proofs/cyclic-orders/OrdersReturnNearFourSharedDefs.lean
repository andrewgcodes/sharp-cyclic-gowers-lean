import OrdersReturnNearFourBridgeDefs
import OrdersPartnersNearFourAdapter

/-! Three independent-label observations on the same event. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false

open scoped Pointwise

def ThreeShared : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, A ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p r : ℕ} [Fact (Nat.Prime p)], r ≤ A*n → ∀ T : ZMod p → Fin r → ℤ,
      Regular (A*n) T → (∀ x i, (T x i).natAbs ≤ 2^(A*n)) →
    ∀ {Ω I J X Y : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
      [Fintype J] [Nonempty J] [Fintype X] [Fintype Y],
      Fintype.card X ≤ 2^(A*n) → Fintype.card Y ≤ 2^(A*n) →
      ∀ (E : Ω → Prop), eps (A*n) ≤ pr E →
      ∀ (e : Fin 3 → Ω ≃ I × J) (u : Fin 3 → I → ZMod p → X) (v : Fin 3 → J → ZMod p → Y),
      ∃ (S : Finset (Fin r → ℤ)) (E' : Ω → Prop),
        S ⊆ Cube.values T ∧ (Cube.values T).card ≤ 2^(C*n)*S.card ∧
        (∀ z, E' z → E z) ∧ eps (C*n) ≤ pr E' ∧
        ∀ i z, E' z → ∀ x ∈ S-S, WordSplit (C*n) T (u i (e i z).1) (v i (e i z).2) x

end Cyclic.Orders.NearFour
end
