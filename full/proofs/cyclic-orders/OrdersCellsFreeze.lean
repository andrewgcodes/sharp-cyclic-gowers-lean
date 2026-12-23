import OrdersCells

/-! Freeze a pointwise multiplier only after choosing the
same-class reference at every point. -/
noncomputable section
namespace Cyclic.Orders.Joint.Cells
open Finset
open Cube (pr)
open Cyclic.Orders.Coefficients (avg_sum_finset)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I H K : Type} [Fintype I] [Nonempty I] {δ α : ℝ}
    {P : H → I → Prop} {Q : H → H → I → Prop}
open Rectify (Admissible)
open NearFour.Metric (Close)
variable {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R : ℝ} {M : ℕ}

theorem single (hM : 1 ≤ M) (S : I → Prop) (f : I → G)
    (h : α ≤ pr (fun i => S i ∧ Admissible π M R (f i))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ α ≤ (M:ℝ) * pr (fun i => S i ∧ Close π R (m • f i)) := by
  let A := fun (j : Fin M) i => S i ∧ Close π R ((j.val+1) • f i)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => pr (A j))
    (show (univ : Finset (Fin M)).Nonempty from ⟨⟨0,hM⟩,mem_univ _⟩)
  refine ⟨j.val+1,by omega,j.isLt,?_⟩
  have hu := Cube.pr_union_bound (P:=A) (fun k => hj k (mem_univ _))
  rw [Counting.size,Fintype.card_fin] at hu
  apply h.trans
  refine (Cube.pr_mono ?_).trans hu
  rintro i ⟨hi,m,hm,hb,he⟩
  refine ⟨⟨m-1,by omega⟩,hi,?_⟩
  simpa [Nat.sub_add_cancel hm] using he

variable [Fintype H] [Nonempty H] {U : Type} [AddCommGroup U]

theorem choose_line (hM : 1 ≤ M) (tag : H → K) (f : I → H → G)
    (d : H → U) (A : I → U →+ G)
    (h : ∀ x y, tag x = tag y →
      pr (fun i => (P x i ∧ P y i) ∧
        ¬ Admissible π M R (f i x-f i y-A i (d x-d y))) ≤ δ)
    (hα : 0 ≤ α) (hp : α ≤ pr (fun z : H × I => P z.1 z.2)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧ ∃ b : I → K → G, ∃ S : H × I → Prop,
      (∀ z, S z → P z.1 z.2) ∧ α^2-δ ≤ (M:ℝ) * pr S ∧
      ∀ x i, S (x,i) → Close π R
        (m • f i x - ((m • A i) (d x) + b i (tag x))) := by
  obtain ⟨r,_,hr⟩ := reference (Q:=fun x y i =>
    Admissible π M R (f i x-f i y-A i (d x-d y))) tag h hα hp
  let g := fun i x => f i x - A i (d x)
  let B := fun z : H × I => P z.1 z.2 ∧ P (r (tag z.1)) z.2
  let w := fun z : H × I => g z.2 z.1 - g z.2 (r (tag z.1))
  obtain ⟨m,hm,hb,hs⟩ := single (π:=π) (R:=R) hM B w (α:=α^2-δ)
    (hr.trans (Cube.pr_mono (by
      rintro ⟨x,i⟩ ⟨hx,hy,he⟩
      refine ⟨⟨hx,hy⟩,?_⟩
      simp only [w,g]
      rw [map_sub,sub_sub_sub_comm] at he
      exact he)))
  refine ⟨m,hm,hb,fun i b => m • g i (r b),_,fun z h => h.1.1,hs,?_⟩
  intro x i hi
  have he := hi.2
  simp only [w,g,smul_sub] at he
  rw [AddMonoidHom.smul_apply,← sub_sub]
  simpa only [g,smul_sub] using he

#print axioms choose_line
end Cyclic.Orders.Joint.Cells
end
