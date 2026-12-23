import OrdersComparisonTriple
import OrdersChartPrune

/-! Freeze one candidate index globally first, then choose
one reference row by Cauchy–Schwarz. This allows an absolute
error at the fit stage independent of the number of candidates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Comparison
open Finset
open Cube (pr)
open Rectify (Admissible Long Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I C X V G E W : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedAddCommGroup W] {π : E →+ V} {β : W →+ G}
  {S : X → Prop} {D : I → Prop} {R L δ τ : ℝ} {M N : ℕ}
  {v : I → G →+ V} {A : I → X →+ V}
variable {U : Type} [Fintype U] [Nonempty U] {α : ℝ}

lemma agree_index (Q : I → U → Prop) (p : I → U → C)
    (h : Counting.size C * α ≤ pr (fun z : I × U => Q z.1 z.2)) :
    ∃ c : C, α ≤ pr (fun z : I × U => Q z.1 z.2 ∧ p z.1 z.2 = c) := by
  let P := fun c (z : I × U) => Q z.1 z.2 ∧ p z.1 z.2 = c
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => pr (P c)) univ_nonempty
  have H := Cube.pr_union_bound (P:=P) (fun j => hc j (mem_univ _))
  refine ⟨c, le_of_mul_le_mul_left (h.trans ((Cube.pr_mono ?_).trans H)) (Counting.size_pos C)⟩
  exact fun _ hz => ⟨_,hz,rfl⟩

theorem match_row (Q : I → U → Prop) (p : I → U → C) (ha : 0 ≤ α)
    (h : Counting.size C * α ≤ pr (fun z : I × U => Q z.1 z.2)) :
    ∃ j, α^2 ≤ pr (fun z : I × U => Q z.1 z.2 ∧ Q j z.2 ∧ p z.1 z.2 = p j z.2) := by
  obtain ⟨c,hc⟩ := agree_index Q p h
  obtain ⟨f,_,hf⟩ := Cells.reference (fun _ : I => ()) (δ:=0)
    (P:=fun i u => Q i u ∧ p i u = c) (Q:=fun _ _ _ => True)
    (fun _ _ _ => by simp [pr,Law.probability]) ha hc
  rw [sub_zero] at hf
  refine ⟨f (),hf.trans (Cube.pr_mono ?_)⟩
  rintro z ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,_⟩
  exact ⟨h₁,h₂,e₁.trans e₂.symm⟩

theorem match_many (Q : I → U → Prop) (p : I → U → C) (ha : 0 ≤ α)
    (h : Counting.size C * α ≤ pr (fun z : I × U => Q z.1 z.2)) :
    ∃ j, α^2/2 ≤ pr (fun i => α^2/2 ≤ pr (fun u =>
      Q i u ∧ Q j u ∧ p i u = p j u)) := by
  obtain ⟨j,hj⟩ := match_row Q p ha h
  let A := fun i u => Q i u ∧ Q j u ∧ p i u = p j u
  have he := Catalogue.prune A (α^2/2) (by positivity)
  have e : pr (fun z : U × I => A z.2 z.1) = pr (fun z : I × U => A z.1 z.2) :=
    Ordered.pr_bij (Equiv.prodComm U I) (fun z => A z.1 z.2)
  rw [e] at he
  refine ⟨j,?_⟩
  have hu : pr (fun z : U × I => α^2/2 ≤ pr (A z.2)) =
      pr (fun i => α^2/2 ≤ pr (A i)) :=
    (Ordered.pr_bij (Equiv.prodComm U I) (fun z => α^2/2 ≤ pr (A z.1))).trans
      (Cube.pr_pad (fun i => α^2/2 ≤ pr (A i)) U)
  have hx := (Cube.pr_mono (P:=fun z : U × I => α^2/2 ≤ pr (A z.2) ∧ A z.2 z.1)
    (fun _ hz => hz.1)).trans hu.le
  exact (show α^2/2 ≤ α^2-α^2/2 by linarith).trans
    ((sub_le_sub hj le_rfl).trans (he.trans hx))

#print axioms match_many
end Cyclic.Orders.Joint.Comparison
end
