import OrdersResponseChart
import OrdersResponseSample

/-! Prune the low-degree fibres before passing to any projected
chart. The retained set is measured in the original triple space. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {n m : ℕ}

theorem pull_projection (D : X × Y → Prop) (hn : eps n ≤ pr D)
    (P : (X → Prop) → Prop) (hp : ∀ B C, P B → (∀ x, C x → B x) → P C)
    (h : ∀ B : X → Prop, (∀ x, B x → ∃ y, D (x,y)) → eps (n+1) ≤ pr B →
      ∃ S, (∀ x, S x → B x) ∧ eps m ≤ pr S ∧ P S) :
    ∃ E, (∀ z, E z → D z) ∧ eps (m+(n+1)) ≤ pr E ∧ P (fun x => ∃ y, E (x,y)) := by
  let B := fun x => eps (n+1) ≤ pr (fun y => D (x,y))
  have hb : eps (n+1) ≤ pr B := Ordered.prune_fibre hn
  obtain ⟨S,hS,hs,he⟩ := h B (fun _ hx => Cube.pr_exists ((eps_pos _).trans_le hx)) hb
  let E := fun z : X × Y => S z.1 ∧ D z
  refine ⟨E,fun _ hz => hz.2,?_,hp _ _ he (fun _ hx => hx.choose_spec.1)⟩
  rw [Ordered.eps_add']
  refine (mul_le_mul_of_nonneg_right hs (eps_pos _).le).trans
    (Cube.pr_partial S (fun x y => E (x,y)) ?_)
  intro x hx
  simpa only [E,hx,true_and] using (show eps (n+1) ≤ pr (fun y => D (x,y)) from hS _ hx)

theorem fit_sections (D : X × Y → Prop) (hn : eps n ≤ pr D)
    (P : X → (Y → Prop) → Prop)
    (h : ∀ x, eps (n+1) ≤ pr (fun y => D (x,y)) →
      ∃ S, (∀ y, S y → D (x,y)) ∧ eps m ≤ pr S ∧ P x S) :
    ∃ E, (∀ z, E z → D z) ∧ eps (n+1+m) ≤ pr E ∧
      ∀ x, (∃ y, E (x,y)) → P x (fun y => E (x,y)) := by
  let B := fun x => eps (n+1) ≤ pr (fun y => D (x,y))
  have hb : eps (n+1) ≤ pr B := Ordered.prune_fibre hn
  have hh (x : X) : ∃ S : Y → Prop, (∀ y, S y → D (x,y)) ∧
      (B x → eps m ≤ pr S) ∧ ((∃ y, S y) → P x S) := by
    by_cases hx : B x
    · obtain ⟨S,hS,hs,he⟩ := h x hx
      exact ⟨S,hS,fun _ => hs,fun _ => he⟩
    exact ⟨fun _ => False,fun _ h => h.elim,fun e => (hx e).elim,fun e => e.choose_spec.elim⟩
  choose S hS h₁ h₂ using hh
  refine ⟨fun z => S z.1 z.2,fun _ hz => hS _ _ hz,?_,h₂⟩
  rw [Ordered.eps_add']
  exact (mul_le_mul_of_nonneg_right hb (eps_pos _).le).trans (Cube.pr_partial B S h₁)

end Cyclic.Orders.Joint.Response
end
