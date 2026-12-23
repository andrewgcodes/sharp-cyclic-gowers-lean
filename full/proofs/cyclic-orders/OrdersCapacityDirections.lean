import OrdersCapacityExtract

/-! A supply of short words carrying pure scalar multiples of
each actual vector gives a large family of distinct sums.
A single linear readout suffices for injectivity. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset Module
open NearFour.ShortGrid (Coeff)
open Menu (cost eval)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E] {d p B H : ℕ}

structure Supply (x : I → E) (y : I → Coeff d) (read : E →+ (Fin d → ℚ))
    (live : E → Prop) (p B H : ℕ) where
  scalars : I → Finset ℚ
  word : ∀ i, scalars i → I → ℤ
  many : ∀ i, p ≤ B*(scalars i).card
  short : ∀ i u, cost (word i u) ≤ H
  pure : ∀ i u, live (eval x (word i u))
  label : ∀ i u, read (eval x (word i u)) = u.val • liftRow (y i)

namespace Supply
variable {x : I → E} {y : I → Coeff d} {read : E →+ (Fin d → ℚ)} {live : E → Prop}
    (A : Supply x y read live p B H) {r : ℕ}
    (b : Fin r → I)

abbrev Choice := ∀ j, ↥(A.scalars (b j))

def total (z : A.Choice b) := ∑ j, A.word (b j) (z j)

lemma size : p^r ≤ B^r * Fintype.card (A.Choice b) := by
  have hh := prod_le_prod' (s:=univ) (fun j _ => A.many (b j))
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin] at hh
  simpa only [Choice,Fintype.card_pi,Fintype.card_coe] using hh

lemma short_sum (z : A.Choice b) : cost (A.total b z) ≤ r*H := by
  simpa only [Fintype.card_fin,total] using cost_sum (fun j => A.word (b j) (z j))
    (fun _ => A.short _ _)

theorem injective (hb : LinearIndependent ℚ (liftRow ∘ y ∘ b)) :
    Function.Injective (fun z => read (eval x (A.total b z))) := by
  intro z w he
  simp only [total,eval_sum,map_sum,A.label] at he
  have hh : ∑ j, ((z j).val - (w j).val) • (liftRow ∘ y ∘ b) j = 0 := by
    simp only [sub_smul,sum_sub_distrib,Function.comp_apply,sub_eq_zero]
    exact he
  have hh' := Fintype.linearIndependent_iff.mp hb _ hh
  exact funext fun j => Subtype.ext (sub_eq_zero.mp (hh' j))

#print axioms injective
end Supply
end Cyclic.Orders.Joint.Capacity
end
