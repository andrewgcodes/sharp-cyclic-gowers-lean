import OrdersCoreScore

/-! A low-degree surviving vertex would improve the score
upon removal. The argument is exact at equality. -/
noncomputable section
namespace Cyclic.Orders.Joint.Core
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] [Nonempty I] {δ : ℝ}

omit [Fintype I] [Nonempty I] in
lemma erase_edges (P : I → I → Prop) (A B : Finset I) {x : I} (hx : x ∈ A) :
    edges P (A.erase x) B + (∑ y ∈ B, incidence P x y) = edges P A B :=
  sum_erase_add _ _ hx

omit [Nonempty I] in
lemma row_count (P : I → I → Prop) (A B : Finset I) {x : I} (hx : x ∈ A) :
    Counting.num (keep P A B x) = ∑ y ∈ B, incidence P x y := by
  rw [Counting.num_sum]
  have hb : B = univ.filter (fun y => y ∈ B) := by ext;simp
  conv_rhs => rw [hb,sum_filter]
  exact sum_congr rfl fun y _ => by by_cases hy : y ∈ B <;> simp [keep,hx,hy,incidence]

theorem degree (P : I → I → Prop) (A B : Finset I)
    (h : ∀ X Y, score P δ X Y ≤ score P δ A B) {x : I} (hx : x ∈ A) :
    δ ≤ pr (keep P A B x) := by
  have hs := h (A.erase x) B
  have hc : ((A.erase x).card:ℝ)+1 = A.card := by
    exact_mod_cast card_erase_add_one hx
  rw [Cube.le_pr,row_count _ _ _ hx]
  unfold score at hs
  nlinarith only [hs,erase_edges P A B hx,congrArg (fun t : ℝ => t*(δ*Counting.size I)) hc]

theorem other (P : I → I → Prop) (A B : Finset I)
    (h : ∀ X Y, score P δ X Y ≤ score P δ A B) {y : I} (hy : y ∈ B) :
    δ ≤ pr (fun x => keep P A B x y) := by
  have hh : ∀ X Y, score (Function.swap P) δ X Y ≤ score (Function.swap P) δ B A := by
    intro X Y
    rw [← flip P,← flip P]
    exact h Y X
  exact (degree _ _ _ hh hy).trans_eq (Cube.pr_congr fun x => by
    simp only [keep,Function.swap];tauto)

#print axioms degree
#print axioms other
end Cyclic.Orders.Joint.Core
end
