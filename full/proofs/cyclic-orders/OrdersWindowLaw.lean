import OrdersCornerWordFifth

/-! Uniform random maps may depend arbitrarily across
locations, except for a small set of pairs. Use the probability of
a single event to bound the exceptional part of its second moment. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



def mass (π : Z → I → X) (D : X → Prop) (z : Z) := pr (D ∘ π z)

structure Trial (π : Z → I → X) (r : ℝ) : Prop where
  one : ∀ (D : X → Prop) (i : I), pr (fun z => D (π z i)) = pr D
  two : ∃ B : I × I → Prop, pr B ≤ r ∧
    ∀ (D : X → Prop) (i j : I), ¬B (i,j) →
      pr (fun z => D (π z i) ∧ D (π z j)) = pr D ^ 2

variable {π : Z → I → X}

theorem Trial.mean (h : Trial π r) (D : X → Prop) :
    (Law.unif Z).avg (mass π D) = pr D := by
  unfold mass
  simp only [Function.comp_def]
  rw [← pr_pair (fun z i => D (π z i)),pr_pair_rev (fun z i => D (π z i))]
  simp only [h.one,Law.avg_const]

lemma square (D : X → Prop) :
    pr (fun y : X × X => D y.1 ∧ D y.2) = pr D ^ 2 := by
  rw [pr_pair (fun i j => D i ∧ D j),sq]
  have he (i : X) : pr (fun j => D i ∧ D j) = (if D i then (1:ℝ) else 0) * pr D := by
    by_cases hi : D i
    · simp [hi]
    simp [hi,pr,Law.probability]
  simp_rw [he]
  rw [Law.avg_mul]
  rfl

#print axioms Trial.mean
#print axioms square
end Cyclic.Orders.Joint.Window
end
