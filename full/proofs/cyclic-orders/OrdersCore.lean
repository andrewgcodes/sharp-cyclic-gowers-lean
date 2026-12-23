import OrdersCoreDelete
import OrdersCatalogueCover

/-! Every written word loses at most twice the degree threshold
in ambient mass. The retained rows have the lower degree bound
inside the final graph itself. -/
noncomputable section
namespace Cyclic.Orders.Joint.Core
open Finset
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] [Nonempty I] {δ : ℝ}

structure Retained (P : I → I → Prop) (δ : ℝ) (E : I → I → Prop) : Prop where
  subset : ∀ x y, E x y → P x y
  left : ∀ x y, E x y → δ ≤ pr (E x)
  right : ∀ x y, E x y → δ ≤ pr (fun u => E u y)
  loss : pr (fun z : I × I => P z.1 z.2 ∧ ¬ E z.1 z.2) ≤ 2*δ

theorem retain (P : I → I → Prop) (hδ : 0 ≤ δ) :
    ∃ E, Retained P δ E := by
  obtain ⟨A,B,h⟩ := maximal P δ
  let F := fun z : I × I => P z.1 z.2
  let E := fun z : I × I => keep P A B z.1 z.2
  refine ⟨keep P A B,⟨fun _ _ he => he.2.2,fun _ _ he => degree _ _ _ h he.1,
    fun _ _ he => other _ _ _ h he.2.1,?_⟩⟩
  have hs := h univ univ
  have h₀ : pr F = edges P univ univ / (Counting.size I*Counting.size I) := by
    simpa only [keep,mem_univ,true_and,F] using mass P univ univ
  have he : pr F ≤ pr E + 2*δ := by
    rw [h₀,show pr E = _ from mass P A B,div_le_iff₀
      (mul_pos (Counting.size_pos I) (Counting.size_pos I)),add_mul,
      div_mul_cancel₀ _ (mul_pos (Counting.size_pos I) (Counting.size_pos I)).ne']
    rw [score,score,card_univ] at hs
    have h₁ : 0 ≤ (A.card+B.card:ℝ)*(δ*Counting.size I) :=
      mul_nonneg (by positivity) (mul_nonneg hδ (Counting.size_nonneg _))
    unfold Counting.size at *
    linarith only [hs,h₁]
  have hu : pr (fun z => F z ∧ E z) = pr E :=
    Cube.pr_congr fun _ => and_iff_right_of_imp fun h => h.2.2
  have hd := Catalogue.remove F E
  rw [hu] at hd
  exact show pr (fun z => F z ∧ ¬E z) ≤ 2*δ by linarith only [he,hd]

#print axioms retain
end Cyclic.Orders.Joint.Core
end
