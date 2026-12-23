import OrdersChartPrune

/-! For a fixed written word keep an induced subgraph maximizing
the edge density minus the price of its two vertex sets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Core
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] [Nonempty I] {δ : ℝ}

def incidence (P : I → I → Prop) (x y : I) : ℝ := if P x y then 1 else 0

def edges (P : I → I → Prop) (A B : Finset I) :=
  ∑ x ∈ A, ∑ y ∈ B, incidence P x y

def score (P : I → I → Prop) (δ : ℝ) (A B : Finset I) :=
  edges P A B - (A.card+B.card:ℝ)*(δ*Counting.size I)

def keep (P : I → I → Prop) (A B : Finset I) (x y : I) := x ∈ A ∧ y ∈ B ∧ P x y

theorem mass (P : I → I → Prop) (A B : Finset I) :
    pr (fun z : I × I => keep P A B z.1 z.2) =
      edges P A B / (Counting.size I*Counting.size I) := by
  rw [Cube.pr_num,Counting.size_prod,Counting.num_sum,Fintype.sum_prod_type,edges]
  apply congrArg (· / (Counting.size I*Counting.size I))
  have ha : A = univ.filter (fun x => x ∈ A) := by ext; simp
  have hb : B = univ.filter (fun y => y ∈ B) := by ext; simp
  conv_rhs => rw [ha,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx]
    conv_rhs => rw [hb,sum_filter]
    exact sum_congr rfl fun y _ => by by_cases hy : y ∈ B <;> simp [keep,hx,hy,incidence]
  simp [keep,hx]

omit [Nonempty I] in
lemma flip (P : I → I → Prop) (δ : ℝ) (A B : Finset I) :
    score P δ A B = score (Function.swap P) δ B A := by
  rw [score,score,add_comm (A.card:ℝ),edges,edges,sum_comm]
  rfl

omit [Nonempty I] in
theorem maximal (P : I → I → Prop) (δ : ℝ) :
    ∃ A B, ∀ X Y, score P δ X Y ≤ score P δ A B := by
  obtain ⟨z,_,h⟩ := exists_max_image univ (fun z : Finset I × Finset I => score P δ z.1 z.2)
    univ_nonempty
  exact ⟨z.1,z.2,fun X Y => h (X,Y) (mem_univ _)⟩

end Cyclic.Orders.Joint.Core
end
