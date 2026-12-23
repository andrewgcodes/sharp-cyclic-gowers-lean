import OrdersComparisonAverage

/-! A single model from a reference row. The matching event
is counted only on successes, so its loss does not enter the
required success probability for an individual row. -/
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
namespace Reading
variable (T : Reading π M R δ C D S v A)
variable {U : Type} [Fintype U] [Nonempty U] {α : ℝ}

omit [Nonempty C] [Fintype C] in
lemma combined {i j : I} (x : X) (hx : S x) (hi : D i) (ha : T.good x i)
    (he : T.pick i x = T.pick j x)
    (B : X →+ G)
    (hh : Admissible π N L (v i (T.val j x - B x))) :
    Admissible π (N*M) (M*L+N*R) (A i x-v i (B x)) := by
  have h := T.agrees x hx i hi ha
  rw [he] at h
  unfold val at hh
  rw [map_sub] at hh
  have H := hh.sub h
  rwa [sub_sub_sub_cancel_left] at H

theorem common (u : U → X) (hu : ∀ z, S (u z))
    (Q : I → U → Prop) (B : I → X →+ G)
    (hs : ∀ j z, Q j z → ∀ i, D i → Admissible π N L (v i (T.val j (u z) - B j (u z))))
    (ha : 0 ≤ α) (hm : Counting.size C * α + δ ≤ pr (fun z : I × U => D z.1 ∧ Q z.1 z.2)) :
    ∃ F : X →+ G, α^2/2 ≤ pr (fun i => D i ∧ α^2/2 ≤ pr (fun z =>
      Admissible π (N*M) (M*L+N*R) (A i (u z)-v i (F (u z))))) := by
  let H := fun i z => (D i ∧ Q i z) ∧ T.good (u z) i
  have hb : pr (fun z : I × U => D z.1 ∧ ¬ T.good (u z.2) z.1) ≤ δ := by
    rw [Cube.pr_pair_rev (fun i z => D i ∧ ¬ T.good (u z) i)]
    exact Law.avg_of_le _ (fun z _ => T.bound _ (hu z))
  have h : Counting.size C * α ≤ pr (fun z : I × U => H z.1 z.2) := by
    apply le_of_add_le_add_right (hm.trans _)
    apply le_trans _ ((Cube.union_bound _ _).trans (add_le_add le_rfl hb))
    exact Cube.pr_mono fun z hz => or_iff_not_imp_right.mpr fun he =>
      ⟨hz,of_not_not fun ha' => he ⟨hz.1,ha'⟩⟩
  obtain ⟨j,hj⟩ := match_many H (fun i z => T.pick i (u z)) ha h
  by_cases hα : α = 0
  · exact ⟨B j,by rw [hα,zero_pow (by decide : 2 ≠ 0),zero_div];exact (Cube.pr_range _).1⟩
  refine ⟨B j,hj.trans (Cube.pr_mono ?_)⟩
  intro i hi
  obtain ⟨z,hz⟩ := Cube.pr_exists (lt_of_lt_of_le (by positivity) hi)
  refine ⟨hz.1.1.1,hi.trans (Cube.pr_mono ?_)⟩
  rintro y ⟨h₁,h₂,h₃⟩
  exact T.combined _ (hu y) h₁.1.1 h₁.2 h₃ (B j) (hs j y h₂.1.2 i h₁.1.1)

#print axioms common
end Reading
end Cyclic.Orders.Joint.Comparison
end
