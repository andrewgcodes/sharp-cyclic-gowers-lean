import OrdersNominationVertical

/-! Simultaneous control for the prescribed field relations on
a fixed private plane. Each summand can use its own two lines. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {p r s d n l k : ℕ} [NeZero p] {A : ZMod p × ZMod p → Prop}
    {q : ZMod p → ZMod p → V} (M : Plane p r s d n A q)

theorem differences (B K : ℕ) (hK : 2 ≤ K) (hb : k+(l+1)+2*n ≤ B*K)
    (hr : (B+6)*((r+1)*(s+1)+(d+d)) + 1 ≤ (2^K)^3) :
    ∃ m ≤ (B+6)*((r+1)*(s+1)+(d+d)), ∃ U : Fin m → V,
    ∀ {J I : Type} [Fintype J] [Fintype I] (w : J → ℤ) (u : J → I → ℤ)
      (b b' : J → ZMod p) (x : J → I → ZMod p) (v : J → Option (Fin s) → ℤ),
      cost w ≤ 2^k → (∀ j, cost (u j) ≤ 2^l) →
      (∀ j, w j ≠ 0 → ∀ i, u j i ≠ 0 → A (b j,x j i) ∧ A (b' j,x j i)) →
      (∀ j i, eval (fun a => aug (M.Y (x j a))) (u j) i = (v j i:ℝ)) →
      (∀ i, eval (fun j => (b j-b' j)*(v j i:ZMod p)) w = 0) →
      IBox (8*K) U
        (eval (fun j => eval (q (b j) ∘ x j) (u j) - eval (q (b' j) ∘ x j) (u j)) w) := by
  obtain ⟨m,hm,U,H⟩ := M.integral_menu B K hK hb hr
  refine ⟨m,hm,U,?_⟩
  intro J I _ _ w u b b' x v hw hu ha hv he
  rw [← aggregate_eval]
  exact H (locations x) _ (aggregate_cost b b' hw hu)
    (aggregate_support ha) (M.tensor_zero w u b b' x v hv he)

#print axioms differences
end Plane
end Cyclic.Orders.Joint.Menu
end
