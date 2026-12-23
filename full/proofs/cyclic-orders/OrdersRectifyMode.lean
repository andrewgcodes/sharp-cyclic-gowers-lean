import OrdersRectifySeparate

/-! A symmetric cocycle can be corrected directly. Comparing
two shifted instances controls every fixed increment. Only the
base points are averaged over. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
open Cube (pr)
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]

def Shift (v : I → X) (x : X) :=
  ∀ P : X → Prop, pr (fun i => P (x+v i)) ≤ pr (fun i => P (v i)) + 1/100

lemma high_row (P : I → I → Prop)
    (h : pr (fun z : I × I => ¬ P z.1 z.2) ≤ 1/20) :
    ∃ i, pr (fun j => ¬ P i j) ≤ 1/20 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => pr (fun j => ¬ P i j)) univ_nonempty
  rw [Cube.pr_pair (fun i j => ¬ P i j)] at h
  exact ⟨i,((Law.unif I).le_avg (fun j _ => hi j (mem_univ _))).trans h⟩

lemma moved (v : I → X) {x} (hx : Shift v x)
    (e : X → X → G) (h : pr (fun z : I × I => e (v z.1) (v z.2) ≠ 0) ≤ 1/100) :
    pr (fun z : I × I => e (x+v z.1) (v z.2) ≠ 0) ≤ 1/50 := by
  rw [Cube.pr_pair_rev (fun i j => e (v i) (v j) ≠ 0)] at h
  rw [Cube.pr_pair_rev (fun i j => e (x+v i) (v j) ≠ 0)]
  have hh := (Law.unif I).avg_mono (f:=fun j => pr (fun i => e (x+v i) (v j) ≠ 0))
    (g:=fun j => pr (fun i => e (v i) (v j) ≠ 0)+1/100)
    (fun j _ => hx (fun u => e u (v j) ≠ 0))
  rw [Law.avg_add,Law.avg_const] at hh
  linarith only [h,hh]

theorem mode (v : I → X) {x} (hx : Shift v x)
    (e : X → X → G) (h : pr (fun z : I × I => e (v z.1) (v z.2) ≠ 0) ≤ 1/100)
    (he : ∀ i j, e x (v i) + e (x+v i) (v j) = e x (v j) + e (x+v j) (v i)) :
    ∃ i, pr (fun j => e x (v i) ≠ e x (v j)) ≤ 1/20 := by
  have H := moved v hx e h
  have h₂ : pr (fun z : I × I => e (x+v z.2) (v z.1) ≠ 0) ≤ 1/50 :=
    (Cube.pr_equiv (Equiv.prodComm _ _) _).le.trans H
  refine high_row (fun i j => e x (v i) = e x (v j)) (le_trans (Cube.pr_mono ?_)
    ((Cube.union_bound _ _).trans ((add_le_add H h₂).trans (by norm_num))))
  intro z hz
  by_contra hh
  have hn := not_or.mp hh
  have h₀ := he z.1 z.2
  exact hz (by simpa only [not_ne_iff.mp hn.1,not_ne_iff.mp hn.2,add_zero] using h₀)

#print axioms mode
end Cyclic.Orders.Joint.Rectify
end
