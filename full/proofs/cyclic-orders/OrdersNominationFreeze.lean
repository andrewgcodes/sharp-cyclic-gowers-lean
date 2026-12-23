import OrdersNomination

/-! Freeze the seed only after intersecting code success at
the three numerical labels with the capacity event. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {X Y B : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] {n : ℕ}

theorem freeze (E : X → Prop) (he : eps n ≤ pr E)
    (P : X → Y → Prop) (hp : ∀ x, E x → 4/5 ≤ pr (P x))
    (Q : Fin 3 → B → Y → Prop) (q : Fin 3 → X → B)
    (hq : ∀ i b, pr (fun y => ¬ Q i b y) ≤ 1/16) :
    ∃ y : Y, ∃ D : X → Prop, (∀ x, D x → E x) ∧ eps (n+1) ≤ pr D ∧
      (∀ x, D x → P x y) ∧ ∀ x, D x → ∀ i, Q i (q i x) y := by
  let R := fun x y => E x ∧ P x y ∧ ∀ i, Q i (q i x) y
  have h (x) (hx : E x) : eps 1 ≤ pr (R x) := by
    have hu := Cube.pr_union_bound (fun i => hq i (q i x))
    have hv : pr (fun y => ¬ ∀ i, Q i (q i x) y) ≤ 3 * (1/16) := by
      simpa only [not_forall,Counting.size,Fintype.card_fin,Nat.cast_ofNat] using hu
    have ht := Cube.pr_replace (hp x hx) hv
    simp only [R,hx,true_and]
    exact le_trans (by norm_num [eps]) ht
  have H := (mul_le_mul_of_nonneg_right he (eps_pos 1).le).trans (Cube.pr_partial E R h)
  rw [← Ordered.eps_add',Cube.pr_pair_rev R] at H
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => pr (fun x => R x y)) univ_nonempty
  exact ⟨y,fun x => R x y,fun _ hx => hx.1,
    H.trans (Law.avg_of_le _ (fun i _ => hy i (mem_univ _))),
    fun _ hx => hx.2.1,fun _ hx => hx.2.2⟩

#print axioms freeze
end Cyclic.Orders.Joint.Menu
end
