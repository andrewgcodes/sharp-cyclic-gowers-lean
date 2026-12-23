import OrdersCommonLeaves

/-! A missing letter represents zero in both coordinates.
Filtering those positions out preserves all signed evaluations
and can only reduce the cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}

def respects (q : X → V) (P : X → G) (R : AddSubgroup G) (n : ℕ) :=
  ∀ {I : Type} [Fintype I] (x : I → X) (w : I → ℤ),
    cost w ≤ 2^n → eval (q ∘ x) w = 0 → eval (P ∘ x) w ∈ R

def fill (q : X → V) (x : Option X) := x.elim 0 q

variable [Fintype I]

def live (x : I → Option X) := univ.filter fun i => (x i).isSome

def take (x : I → Option X) (i : ↥(live x)) : X :=
  (x i.val).get (mem_filter.mp i.property).2

lemma filter_eval (q : X → V) (x : I → Option X) (w : I → ℤ) :
    eval (q ∘ take x) (w ∘ Subtype.val) = eval (fill q ∘ x) w := by
  have h (i : ↥(live x)) : q (take x i) = fill q (x i.val) := by
    have e := Option.some_get (mem_filter.mp i.property).2
    conv_rhs => rw [← e]
    rfl
  simp only [eval,Function.comp_apply,h]
  rw [univ_eq_attach,sum_attach (live x) (fun i => w i • fill q (x i))]
  refine sum_subset (subset_univ _) ?_
  intro i hi hn
  have hx : x i = none := by
    cases he : x i with
    | none => rfl
    | some a => exact (hn (mem_filter.mpr ⟨hi,by simp [he]⟩)).elim
  simp [hx,fill]

lemma filter_cost (x : I → Option X) (w : I → ℤ) :
    cost (w ∘ (Subtype.val : ↥(live x) → I)) ≤ cost w := by
  simp only [cost,Function.comp_apply]
  rw [univ_eq_attach,sum_attach (live x) (fun i => (w i).natAbs)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem respects.zero {q : X → V} {P : X → G} {R : AddSubgroup G}
    (h : respects q P R n) : respects (fill q) (fill P) R n := by
  intro I _ x w hw he
  rw [← filter_eval] at he ⊢
  exact h _ _ ((filter_cost x w).trans hw) he

#print axioms respects.zero
end Cyclic.Orders.Joint.Activation
end
