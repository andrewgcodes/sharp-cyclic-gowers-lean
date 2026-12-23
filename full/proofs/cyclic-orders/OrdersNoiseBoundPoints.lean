import OrdersNoiseBoundClose

/-! Choose one error lift for each relevant point and
label. The number of such choices has no effect on the final
radius. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}


def near (π : Vec r →+ G) (P : Fin d → G) (W : Fin e → G) (n s : ℕ) (x : G) :=
  ∃ y, Mask.joint P W n y ∧ Close π s (x-y)

variable [Fintype I] [Nonempty I] [Fintype α]

theorem metric (h : Tuning d e m n B M T R L J) (hn : 1 ≤ n)
    (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G) (s : ℕ) (X : α → G) :
    ∃ S, (99/100 ≤ Cube.pr (fun a : Fin (m+1) → I => ∀ u,
      (∀ j, near π (P (a j)) W n s (X u)) → S u)) ∧
      relations π B M (2*B*↑(radius r (B*(B*(B*T))*s)+1)) J X S := by
  have sel (z : I × α) : ∃ v : Vec r, ‖v‖ ≤ s ∧
      (near π (P z.1) W n s (X z.2) → Mask.joint (P z.1) W n (X z.2 - π v)) := by
    by_cases hs : near π (P z.1) W n s (X z.2)
    · obtain ⟨y,hy,v,hv,he⟩ := hs
      exact ⟨v,hv,fun _ => by rw [he,sub_sub_cancel];exact hy⟩
    exact ⟨0,by simp,fun hx => (hs hx).elim⟩
  choose V hV hh using sel
  let E := Fintype.equivFin (I × α)
  let U := V ∘ E.symm
  obtain ⟨S,hS,hr⟩ := arbitrary_group h hn P W (π ∘ U) U (fun i => hV (E.symm i))
    (π ∘ axes r) X
  refine ⟨S,hS.trans (Cube.pr_mono ?_),bound hr⟩
  intro a ha u hu
  apply ha u
  intro j
  refine ⟨E (a j,u),?_⟩
  simpa only [Function.comp_apply,U,Equiv.symm_apply_apply] using hh (a j,u) (hu j)

#print axioms metric

end Cyclic.Orders.Joint.Smoothed
end
