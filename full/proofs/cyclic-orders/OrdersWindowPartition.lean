import OrdersWindowReject

/-! A partition identity valid for any finite label set,
including labels missing from the accepted domain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



def fibre (D : X → Prop) (f : X → V) (v : V) (x : X) := D x ∧ f x = v

lemma partition (D : X → Prop) (f : X → V) :
    ∑ v, pr (fibre D f v) = pr D := by
  simp only [pr,Law.probability]
  rw [← Law.avg_sum (Law.unif X) (fun x v => if fibre D f v x then (1:ℝ) else 0)]
  apply Law.avg_congr
  intro x _
  by_cases hx : D x <;> simp [fibre,hx]

lemma split_on (D : X → Prop) (f : X → V) (P : V → Prop) :
    pr (fun x => D x ∧ P (f x)) = ∑ v, if P v then pr (fibre D f v) else 0 := by
  rw [← partition (fun x => D x ∧ P (f x)) f]
  apply sum_congr rfl
  intro v _
  by_cases h : P v
  · rw [if_pos h]
    refine pr_congr ?_
    intro x
    unfold fibre
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,z.2.symm ▸ h⟩,z.2⟩⟩
  rw [if_neg h]
  have he : fibre (fun x => D x ∧ P (f x)) f v = fun _ => False := by
    funext x
    exact propext ⟨fun z => h (z.2 ▸ z.1.2),False.elim⟩
  simp [he,pr,Law.probability]

#print axioms split_on
end Cyclic.Orders.Joint.Window
end
