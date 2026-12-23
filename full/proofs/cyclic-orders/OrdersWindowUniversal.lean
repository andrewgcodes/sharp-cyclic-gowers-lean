import OrdersWindowChoose

/-! Every later choice of labels transfers through the
same sample. No averaging over a predetermined family is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



variable {π : Z → I → X}

omit [Fintype Z] [Nonempty Z] in
theorem transfer (π : Z → I → X) {B : ℝ} (hb : 0 ≤ B) (D : X → Prop) (f : X → V)
    (z : Z) (P : V → Prop) :
    pr (fun i => kept π B D f z i ∧ P (f (π z i))) ≤ B * pr (fun x => D x ∧ P (f x)) := by
  have he : (fun i => kept π B D f z i ∧ P (f (π z i))) =
      fun i => (D ∘ π z) i ∧ (ample π B D f z ((f ∘ π z) i) ∧ P ((f ∘ π z) i)) := by
    funext i
    exact propext and_assoc
  rw [he,split_on (D ∘ π z) (f ∘ π z) (fun v => ample π B D f z v ∧ P v),
    split_on D f P,mul_sum]
  apply sum_le_sum
  intro v _
  split
  next h => rw [if_pos h.2];exact h.1
  exact mul_nonneg hb (by split; exact (pr_range _).1; exact le_rfl)

theorem Trial.universal (h : Trial π r) (hr : 0 ≤ r) (hc : size V * r ≤ 3)
    (D : X → Prop) (f : X → V) (hp : eps n ≤ pr D) :
    ∃ (z : Z) (A : I → Prop), (∀ i, A i → D (π z i)) ∧ eps (n+1) ≤ pr A ∧
      ∀ (P : V → Prop) (t : ℕ), eps t ≤ pr (fun i => A i ∧ P (f (π z i))) →
        eps (t+(n+3)) ≤ pr (fun x => D x ∧ P (f x)) := by
  obtain ⟨z,hz⟩ := h.choose hr hc D f hp
  refine ⟨z,_,fun _ hi => hi.1,hz,?_⟩
  intro P t ht
  have he := ht.trans (transfer π (by positivity : (0:ℝ) ≤ 2^(n+3)) D f z P)
  rw [Ordered.eps_add',show eps (n+3) = 1/(2:ℝ)^(n+3) from rfl,mul_one_div,
    div_le_iff₀ (by positivity),mul_comm]
  exact he

#print axioms transfer
#print axioms Trial.universal
end Cyclic.Orders.Joint.Window
end
