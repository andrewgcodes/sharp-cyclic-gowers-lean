import OrdersCapacityMatrix

/-! All bounded signed sums of one block share a single row
space. This includes words with both complete and coarse-only
letters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}
open Module
variable (A : Chart.Data n K C Z) {d m l : ℕ}

lemma contains (hz : Lifts n Z) (hc : C^9 ≤ 2^l) :
    1 ≤ (columnSet A H l).card := by
  apply card_pos.mpr
  exact ⟨_,column_mem A hz hc (fun _ : Unit => 0) (fun _ => False) (fun _ => 0)
    (by simp [cost])⟩

lemma in_span (x : I → ZMod p) (ok : I → Prop) (y : I → Coeff d) (w : I → ℤ)
    (j : Fin ((1+r)+r)) :
    liftRow (eval (vectorTerms A x ok y) w j) ∈
      Submodule.span ℚ (Set.range (liftRow ∘ y)) := by
  have he : liftRow (eval (vectorTerms A x ok y) w j) =
      ∑ a, ((w a:ℚ) * coordinate A (x a) (ok a) j) • liftRow (y a) := by
    funext i
    simp only [liftRow,eval,Finset.sum_apply,Pi.smul_apply,vectorTerms,Activation.outer]
    simp only [smul_eq_mul,Int.cast_sum,Int.cast_mul,mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self a))

theorem upper (hz : Lifts n Z) (hc : C^9 ≤ 2^l)
    (x : I → ZMod p) (ok : I → Prop) (y : I → Coeff d) (hy : ∀ a i, (y a i).natAbs ≤ 2^m)
    (S : Finset (I → ℤ)) (hs : ∀ w ∈ S, cost w ≤ 2^H) :
    (S.image (eval (vectorTerms A x ok y))).card ≤
      (p*2^columnCost r n (H+m) l) ^
      finrank ℚ (Submodule.span ℚ (Set.range (liftRow ∘ y))) := by
  refine le_trans (matrix_count _ (columnSet A (H+m) l) _ ?_ ?_ (contains A hz hc))
    (Nat.pow_le_pow_left (column_card A _ _) _)
  · rintro _ hw i
    obtain ⟨w,_,rfl⟩ := mem_image.mp hw
    exact in_span A x ok y w i
  rintro _ hw i
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  exact column_range A hz hc x ok y w hy (hs _ hw') i

#print axioms upper
end Cyclic.Orders.Joint.Capacity
end
