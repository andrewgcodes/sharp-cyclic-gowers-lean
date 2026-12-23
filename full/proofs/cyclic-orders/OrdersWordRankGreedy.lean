import OrdersWordRankDigit

/-! Adding a point outside the existing cover makes
all new digit strings distinguishable, over any abelian group.
The resulting alternative stops at an arbitrary given rank. -/
noncomputable section
namespace Cyclic.Orders.Joint.Packing
open Finset Sharp
open Cube (pr)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n k m t a : ℕ} {V X : Type} [AddCommGroup V]


def Unique (n : ℕ) (P : Fin d → V) := Function.Injective (number (n:=n) P)

theorem extend (P : Fin d → V) (h : Unique n P) (x : V) (hx : ¬ Multiple n P x) :
    Unique n (Fin.cons x P) := by
  intro u v he
  rcases lt_trichotomy (u 0).val (v 0).val with h' | h' | h'
  · exact False.elim (hx (collision P x he.symm h'))
  · rw [split,split,h'] at he
    have ht := h (add_left_cancel he)
    exact (Fin.cons_self_tail u).symm.trans
      ((congrArg₂ (fun a b => (Fin.cons a b : Digits n (d+1))) (Fin.ext h') ht).trans
        (Fin.cons_self_tail v))
  exact False.elim (hx (collision P x he h'))

theorem dichotomy (A : V → Prop) (n k : ℕ) :
    (∃ d < k, ∃ P : Fin d → V, (∀ i, A (P i)) ∧ ∀ x, A x → Multiple n P x) ∨
      ∃ P : Fin k → V, (∀ i, A (P i)) ∧ Unique n P := by
  induction k with
  | zero =>
    exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    rcases ih with ⟨d,hd,P,hP,hx⟩|⟨P,hP,h⟩
    · exact Or.inl ⟨d,by omega,P,hP,hx⟩
    by_cases h₀ : ∀ x, A x → Multiple n P x
    · exact Or.inl ⟨k,by omega,P,hP,h₀⟩
    push Not at h₀
    obtain ⟨x,hx,hm⟩ := h₀
    refine Or.inr ⟨_,?_,extend P h x hm⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hx
    | succ i => simpa only [Fin.cons_succ] using hP i

#print axioms extend
#print axioms dichotomy
end Cyclic.Orders.Joint.Packing
end
