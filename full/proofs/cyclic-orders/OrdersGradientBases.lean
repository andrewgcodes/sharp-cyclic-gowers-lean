import OrdersGradientSlopes

/-! Control the frequency of unsuitable bases by averaging the
defect test. The four shifted arguments may use dependent choices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
variable {J : Type} [Fintype J] [Nonempty J]

lemma tail (P : I → J → Prop)
    (h : pr (fun z : I × J => P z.1 z.2) ≤ 1/2000) :
    pr (fun i => ¬ pr (P i) ≤ 1/20) ≤ 1/100 := by
  rw [Cube.pr_pair P] at h
  let s := fun i => ¬ pr (P i) ≤ 1/20
  have hh : pr s * (1/20) ≤ (Law.unif I).avg (fun i => pr (P i)) := by
    rw [mul_comm,pr,Law.probability,← Law.avg_smul]
    apply Law.avg_mono
    intro i _
    split
    · rename_i hi
      rw [mul_one]
      exact (lt_of_not_ge hi).le
    rw [mul_zero]
    exact (Cube.pr_range _).1
  change pr s ≤ _
  linarith only [hh,h]

theorem pair (v : I → X) (x : X) (hx : Shift v x)
    (P : X → Prop) (h : pr (fun i => ¬ P (v i)) ≤ 1/100) :
    pr (fun i => ¬ (P (x+v i) ∧ P (v i))) ≤ 3/100 := by
  have hm := hx (fun z => ¬ P z)
  refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
    ((add_le_add hm h).trans ?_))
  · intro i hi
    exact or_iff_not_imp_left.mpr fun ha hb => hi ⟨of_not_not ha,hb⟩
  linarith only [h]

theorem four (v : I → X) (x y : X) (hx : Shift v x) (hy : Shift v y)
    (P : X → Prop) (h : pr (fun i => ¬ P (v i)) ≤ 1/100)
    (Q : I → I → Prop) (hq : pr (fun z : I × I => ¬ Q z.1 z.2) ≤ 1/4) :
    ∃ i j, (P (x+v i) ∧ P (v i)) ∧ (P (y+v j) ∧ P (v j)) ∧ Q i j := by
  let A := fun w i => P (w+v i) ∧ P (v i)
  have hl : pr (fun z : I × I => ¬ A x z.1) ≤ 3/100 :=
    (Cube.pr_pad _ _).le.trans (pair v _ hx P h)
  have hr : pr (fun z : I × I => ¬ A y z.2) ≤ 3/100 :=
    (Cube.pr_equiv (Equiv.prodComm I I) (fun z => ¬ A y z.1)).le.trans
      ((Cube.pr_pad _ _).le.trans (pair v _ hy P h))
  have hu := (Cube.union_bound _ _).trans (add_le_add hl
    ((Cube.union_bound _ _).trans (add_le_add hr hq)))
  have he : pr (fun z : I × I => ¬ (A x z.1 ∧ A y z.2 ∧ Q z.1 z.2)) ≤
      3/100 + (3/100 + 1/4) := by
    apply le_trans _ hu
    refine Cube.pr_mono ?_
    intro z hz
    exact or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ h₃ =>
      hz ⟨of_not_not h₁, of_not_not h₂, h₃⟩
  rw [Cube.pr_not] at he
  obtain ⟨z,hz⟩ := Cube.pr_exists (show 0 < pr (fun z : I × I =>
    A x z.1 ∧ A y z.2 ∧ Q z.1 z.2) by linarith only [he])
  exact ⟨z.1,z.2,hz⟩

#print axioms four
end Cyclic.Orders.Joint.Gradient
end
