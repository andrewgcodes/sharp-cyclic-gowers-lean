import OrdersArrayLiftGenerator

/-! Both orientations of each generator may be transported
with the same bound. No lattice adjustment is needed
until the entire path has been moved. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (axis cut)
variable {G : Model d} {b : Vec d} {R : ℝ}


lemma Within.reverse {x y : Vec d} {L : ℝ} (h : Within G x y L) : Within G y x L := by
  obtain ⟨r,hr,hle⟩ := h
  exact ⟨_,hr.symm,hle⟩

theorem left_chain (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R) (hR : 0 ≤ R)
    {x y : Vec d} {r : ℝ} (h : G.Chain Model.isAxis x y r) :
    Within G (G.mul b x) (G.mul b y) ((1+d*R)^G.step * r) := by
  induction h with
  | refl => exact Within.refl _ (by simp)
  | @step y r _ v hv ih =>
    rw [mul_add]
    exact ih.append (left_step hs hb hR hv y)
  | @back y r _ v hv ih =>
    have ht := left_step hs hb hR hv (G.mul (G.inv v) y)
    rw [G.mul_inv_cancel] at ht
    rw [mul_add]
    exact ih.append ht.reverse

theorem left_word (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R) (hR : 0 ≤ R)
    (x y : Vec d) :
    G.wordDist (G.mul b x) (G.mul b y) ≤ (1+d*R)^G.step * G.wordDist x y := by
  apply Nil.le_mul_inf (G.word_costs_nonempty x y) (by positivity)
  rintro r ⟨z,hr,he⟩
  obtain ⟨s,hc,hle⟩ := left_chain hs hb hR hr
  exact (csInf_le (G.costs_bddBelow Model.isAxis _ _)
    ⟨_,hc,he.mul_left b⟩).trans hle

#print axioms Within.reverse
#print axioms left_chain
#print axioms left_word

end Cyclic.Orders.Joint.ArrayLift
end
