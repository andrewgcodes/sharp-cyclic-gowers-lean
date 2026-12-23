import OrdersPrivateLine

/-! The field relation uses the original labels. The translation
of the first label cancels in its two occurrences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
namespace Plane
variable {V : Type} [AddCommGroup V] [Module ℝ V] {p r s d n m b k : ℕ}
  [Fact (Nat.Prime p)] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def FieldWords (M : Plane p r s d n A q) (b k : ℕ) (U : Fin m → V) (L : ℕ) :=
  ∀ {J I : Type} [Fintype J] [Fintype I] (w : J → ℤ) (u : J → I → ℤ)
    (y y' : J → ZMod p) (x : J → I → ZMod p) (v : J → Option (Fin s) → ℤ)
    (a c : ZMod p), cost w ≤ 2^k → (∀ j, cost (u j) ≤ 2^b) →
    (∀ j, w j ≠ 0 → ∀ i, u j i ≠ 0 → A (y j+a,x j i+c) ∧ A (y' j+a,x j i+c)) →
    (∀ j i, eval (shifted M.Y c ∘ x j) (u j) i = (v j i:ℝ)) →
    (∀ i, eval (fun j => (y j-y' j)*(v j i:ZMod p)) w = 0) →
    IBox L U
      (eval (fun j => eval (fun i => q (y j+a) (x j i+c)) (u j) -
        eval (fun i => q (y' j+a) (x j i+c)) (u j)) w)

theorem field_words (M : Plane p r s d n A q) (B K : ℕ)
    (hK : 2 ≤ K) (hb : k+(b+1)+2*n ≤ B*K)
    (hr : (B+6)*((r+1)*(s+1)+(d+d)) + 1 ≤ (2^K)^3) :
    ∃ l ≤ (B+6)*((r+1)*(s+1)+(d+d)), ∃ U : Fin l → V, M.FieldWords b k U (8*K) := by
  obtain ⟨l,hl,U,H⟩ := M.differences B K hK hb hr
  refine ⟨l,hl,U,?_⟩
  intro J I _ _ w u y y' x v a c hw hu ha hv he
  exact H w u (fun j => y j+a) (fun j => y' j+a) (fun j i => x j i+c) v hw hu ha hv
    (by simpa only [add_sub_add_right_eq_sub] using he)

#print axioms field_words
end Plane
end Cyclic.Orders.Joint.Menu
end
