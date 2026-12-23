import OrdersBracketMalcevGrid

/-! Rational interpolation on the entire signed integral grid. No
continuity or chart assumptions are needed for this discrete step. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open Finset Period
open scoped Classical
set_option autoImplicit false
variable {d k m : ℕ} {w : Fin d → ℕ} {f : Vec d × Vec d → ℝ}

namespace Grid

theorem restricted (hw : ∀ i, 1 ≤ w i) (hp : (axes w).Degree k f) (hi : atGrid f)
    (s : Finset (Index d)) :
    ∃ g, Sharp.Balance.Word w k g ∧
      ∀ x y, integral x → integral y → f (restrictTo s x y) = g x y := by
  induction s using Finset.induction_on generalizing k f with
  | empty =>
    obtain ⟨z,hz⟩ := hi 0 0 integral_zero integral_zero
    refine ⟨_,Sharp.Balance.Word.const (z:ℚ),fun x y _ _ => ?_⟩
    rw [restrict_empty,Rat.cast_intCast]
    exact hz
  | @insert i s hs ih =>
    have hterm (r : Fin (k+1)) :
        ∃ g, Sharp.Balance.Word w k g ∧ ∀ x y, integral x → integral y →
          derived w i r.val f (restrictTo s x y) * bin r.val (entry i (x,y)) = g x y := by
      by_cases h : r.val * w i.2 ≤ k
      · obtain ⟨g,hg,he⟩ := ih (derived_degree hp i r.val) (hi.derived_int w i r.val)
        have H := hg.mul (bin_word w i r.val)
        rw [Nat.sub_add_cancel h] at H
        exact ⟨_,H,fun x y hx hy => by rw [he x y hx hy]⟩
      · refine ⟨_,Sharp.Balance.Word.zero,fun x y _ _ => ?_⟩
        rw [derived_zero hp i _ (lt_of_not_ge h),zero_mul]
    choose g hg he using hterm
    refine ⟨_,Sharp.Balance.Word.sum (s := univ) (F := g) (fun r _ => hg r),
      fun x y hx hy => ?_⟩
    obtain ⟨n,hn⟩ := entry_int i hx hy
    rw [restrict_insert w hs,hn,on_line hw hp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hn,he r x y hx hy]

end Grid

theorem axes_grid (hw : ∀ i, 1 ≤ w i) (hp : (axes w).Degree k f)
    (hi : ∀ x y, integral x → integral y → ∃ n : ℤ, f (x,y) = n) :
    ∃ g, Sharp.Balance.Word w k g ∧
      ∀ x y, integral x → integral y → f (x,y) = g x y := by
  simpa only [Grid.restrict_univ] using Grid.restricted hw hp hi Finset.univ

#print axioms Grid.restricted
#print axioms axes_grid
end Cyclic.Orders.Nil.Malcev
end
