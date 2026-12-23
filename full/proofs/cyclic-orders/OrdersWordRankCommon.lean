import OrdersWordRankRange

/-! On a popular part there is a single denominator.
For tables on coarse labels the coefficient word can be chosen
on the labels, with no dependence on any point in a fibre. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


variable [Fintype X] [Nonempty X]

theorem common (f : X → V) (A : V → Prop) (P : Fin d → V)
    (h : ∀ y, A y → Multiple n P y) (E : X → Prop) (hp : eps t ≤ pr E)
    (hf : ∀ x, E x → A (f x)) :
    ∃ (b : ℕ) (z : V → Fin d → ℤ) (S : X → Prop),
      1 ≤ b ∧ b ≤ 2^n ∧ (∀ y j, (z y j).natAbs ≤ 2^n) ∧
      (∀ x, S x → E x) ∧ eps (t+n) ≤ pr S ∧ ∀ x, S x → b • f x = ev P (z (f x)) := by
  have all (y : V) : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 2^n ∧
      ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^n) ∧ (A y → b • y = ev P z) := by
    by_cases hy : A y
    · obtain ⟨b,hb,hb',z,hz,he⟩ := h y hy
      exact ⟨b,hb,hb',z,hz,fun _ => he⟩
    exact ⟨1,le_rfl,Nat.one_le_two_pow,0,by simp,fun h => False.elim (hy h)⟩
  choose b hb hs z hz he using all
  let key (x : X) : Fin (2^n) := ⟨b (f x)-1,by have := hb (f x);have := hs (f x);omega⟩
  obtain ⟨i,hi⟩ := Return.pigeon E key hp
  refine ⟨i.val+1,z,_,by omega,i.isLt,hz,fun _ h => h.1,hi,?_⟩
  intro x hx
  have hv : b (f x) - 1 = i.val := congrArg Fin.val hx.2
  rw [show i.val+1=b (f x) by have := hb (f x);omega]
  exact he _ (hf x hx.1)

#print axioms common
end Cyclic.Orders.Joint.Packing
end
