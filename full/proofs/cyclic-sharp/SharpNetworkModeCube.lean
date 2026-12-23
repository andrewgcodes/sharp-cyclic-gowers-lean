import SharpNetworkModeDefs
import SharpDenomStraight
import SharpDescentCube

/-! Affine inputs give a correction of total Boolean degree at most three.
Its alternating product vanishes on the full four-cube, before integration. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

open Twist (Corner4 affine4)

section Affine
variable {X : Type} [AddCommGroup X]

theorem vertex_affine (x : X) (h : Fin 4 → X) : affine4 (Gowers.vertex h x) := by
  intro w i j hij
  by_cases hi : i ∈ w
  · rw [insert_eq_of_mem (mem_insert_of_mem hi),insert_eq_of_mem hi]
  by_cases hj : j ∈ w
  · rw [insert_eq_of_mem hj,add_comm]
  have hi' : i ∉ insert j w := by simp [hi,hij]
  simp only [Gowers.vertex,sum_insert hi',sum_insert hi,sum_insert hj]
  abel

lemma affine_step {q : Corner4 → X} (hq : affine4 q) (i : Fin 4)
    (w : Corner4) (hi : i ∉ w) :
    q (insert i w) = q w + (q {i} - q ∅) := by
  induction w using Finset.induction_on with
  | empty => simp
  | @insert j w hj ih =>
    have he : i ≠ j := fun h => hi (h ▸ mem_insert_self _ _)
    have hw : i ∉ w := fun h => hi (mem_insert_of_mem h)
    have hh := hq w i j he
    rw [ih hw] at hh
    apply add_left_cancel (a := q w)
    rw [hh]
    abel

lemma affine_rep {q : Corner4 → X} (hq : affine4 q) :
    q = Gowers.vertex (fun i => q {i} - q ∅) (q ∅) := by
  funext w
  unfold Gowers.vertex
  induction w using Finset.induction_on with
  | empty => simp
  | @insert i w hi ih =>
    rw [affine_step hq i w hi,sum_insert hi,ih]
    abel

lemma affine_map {Y : Type} [AddCommGroup Y] {q : Corner4 → X}
    (hq : affine4 q) (f : X →+ Y) : affine4 (fun w => f (q w)) := by
  intro w i j hij
  exact (map_add _ _ _).symm.trans ((congrArg f (hq w i j hij)).trans (map_add _ _ _))

lemma affine_poly {q : Corner4 → ℝ} (hq : affine4 q) : BoolPoly 1 q := by
  have he := Lower.real_vertex (fun i : Fin 4 => q {i} - q ∅) (q ∅)
  exact (affine_rep hq).symm ▸ he

lemma real_poly {k : ℕ} {q : Corner4 → Vec k} (hq : affine4 q) (i : Fin k) :
    BoolPoly 1 (fun w => q w i) :=
  affine_poly (fun w j l h => congrFun (hq w j l h) i)

lemma label_poly {k : ℕ} {q : Corner4 → Z k} (hq : affine4 q) (i : Fin k) :
    BoolPoly 1 (fun w => (q w i:ℝ)) := by
  apply affine_poly
  intro w j l h
  have he := congrArg (fun u : Z k => (u i:ℝ)) (hq w j l h)
  simpa only [Pi.add_apply,Int.cast_add] using he
end Affine

theorem correction_degree (u : Corner4 → Act G χ) (l : Corner4 → Label G)
    (t : Corner4 → Pass G χ) (hu : affine4 u) (hl : affine4 l) (ht : affine4 t) :
    BoolPoly 3 (fun w => straightPhase G χ (active G χ U (u w)) (l w)
      (inclusion G χ U (t w))) := by
  let a := fun w => active G χ U (u w)
  let v := fun w => inclusion G χ U (t w)
  have ha : affine4 a := affine_map hu (active G χ U).toAddMonoidHom
  have hv : affine4 v := affine_map ht (inclusion G χ U).toAddMonoidHom
  have hc (i) : BoolPoly 2 (fun w => C G (a w) (v w) i) := by
    have hh := (cross_bool (w₂_cross G i) (real_poly ha) (real_poly hv)).scale (-1)
    simpa only [w₂,Pi.neg_apply,neg_one_mul,neg_neg] using hh
  have h₁ : BoolPoly 3 (fun w => pairing (l w) (C G (a w) (v w))) :=
    (BoolPoly.grading 4).sum (s := univ)
      (f := fun i w => (l w i:ℝ) * C G (a w) (v w) i) (fun i _ => (label_poly hl i).mul (hc i))
  have h₂ := cross_bool (H_cross G χ) (real_poly ha) (real_poly hv)
  exact (h₁.add h₂).add (q_degree_of G χ (real_poly hv))

theorem cube_cancel (f : G.Space → ℂ) (χ : Z (count G 3)) (U : Split (M G χ))
    (u : Corner4 → Act G χ) (l : Corner4 → Label G) (t : Corner4 → Pass G χ)
    (hu : affine4 u) (hl : affine4 l) (ht : affine4 t) :
    (∏ w, Gowers.twist w.card (Fmode G f χ U (u w) (l w) (t w))) =
      ∏ w, Gowers.twist w.card (mode G f (U.realEquiv.symm (u w,t w)) (l w) χ) := by
  simp only [Fmode,straight,Gowers.twist_mul,prod_mul_distrib,join_axes]
  rw [Lower.cubic_cancel (correction_degree G χ U u l t hu hl ht),one_mul]

#print axioms vertex_affine
#print axioms correction_degree
#print axioms cube_cancel

end Cyclic.Sharp.Vertical.Mode
end
