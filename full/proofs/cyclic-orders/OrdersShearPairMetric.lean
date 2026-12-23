import OrdersShearPairCost

/-! Take the two word infima separately. Replacing each
word distance by the corresponding chain estimate pays for
the two dimensions additively. -/
noncomputable section
namespace Cyclic.Orders.Joint.Shear
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {k r i j n A : ℕ}
open ArrayLift (Layer profile)
open Nil (Vec)
open Nil (axis)
variable {v w : Vec (dim k r)} {P : Coefficients k r} {x y : Shifts k r}
variable {B : ℝ}
open Gowers
open Control.Period (phase_norm)
variable {L : ℝ} {a b : ℂ}
variable {l s : ℕ} {Q : Coefficients l s} {x' y' : Shifts l s} {M : ℝ}


lemma inf_pair {S T : Set ℝ} {u C : ℝ} (hs : S.Nonempty) (ht : T.Nonempty)
    (hc : 0 ≤ C) (h : ∀ v ∈ S, ∀ w ∈ T, u ≤ C*(v+w)) :
    u ≤ C*(sInf S+sInf T) := by
  rw [mul_add]
  apply sub_le_iff_le_add.mp
  apply Nil.le_mul_inf hs hc
  intro v hv
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  exact Nil.le_mul_inf ht hc fun w hw => sub_le_iff_le_add'.mpr
    (by rw [← mul_add]; exact h v hv w hw)

theorem pair_word (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx' : ‖x'‖ ≤ B) (hy' : ‖y'‖ ≤ B) (hg : JointGuard B x y x' y' a b)
    (P : Coefficients k r) (Q : Coefficients l s) :
    ‖b*e (evaluate P y + evaluate Q y') - a*e (evaluate P x + evaluate Q x')‖ ≤
      jointRate k r l s B *
        ((raw k r).model.wordDist (point (nearest P) x) (point (nearest P) y) +
        (raw l s).model.wordDist (point (nearest Q) x') (point (nearest Q) y')) := by
  refine inf_pair (S:=wordCosts P x y) (T:=wordCosts Q x' y')
    ((raw k r).model.word_costs_nonempty _ _) ((raw l s).model.word_costs_nonempty _ _)
    ((by norm_num : (0:ℝ) ≤ 2).trans (jointRate_ge k r l s hB)) ?_
  exact fun _ hv _ hw => pair_cost hB hx hy hx' hy' hg hv hw

theorem pair_dist (hB : 1 ≤ B) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hx' : ‖x'‖ ≤ B) (hy' : ‖y'‖ ≤ B) (hg : JointGuard B x y x' y' a b)
    (P : Coefficients k r) (Q : Coefficients l s) :
    ‖b*e (evaluate P y + evaluate Q y') - a*e (evaluate P x + evaluate Q x')‖ ≤
      jointRate k r l s B *
        (dim k r * (raw k r).model.dist (point (nearest P) x) (point (nearest P) y) +
        dim l s * (raw l s).model.dist (point (nearest Q) x') (point (nearest Q) y')) :=
  (pair_word hB hx hy hx' hy' hg P Q).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((raw k r).model.compare_word _ _).2 ((raw l s).model.compare_word _ _).2)
    ((by norm_num : (0:ℝ) ≤ 2).trans (jointRate_ge k r l s hB)))

#print axioms inf_pair
#print axioms pair_word
#print axioms pair_dist

end Cyclic.Orders.Joint.Shear
end
