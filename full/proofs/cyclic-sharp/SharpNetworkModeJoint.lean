import SharpNetworkModeTwist

/-! The form and its commutator matrix are affine in the integer label;
the automorphy constant is independent even of the label. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

open Twist (Corner4 affine4)

lemma affine_form {l : Corner4 → Label G} (hl : affine4 l) :
    affine4 (fun w => twistForm G χ U (l w)) := by
  intro w i j hij
  funext x y
  have hp := congrArg
    (fun a => pairing a (C G (inclusion G χ U x) (inclusion G χ U y))) (hl w i j hij)
  simp only [pairing_add] at hp
  simp only [Pi.add_apply,twistForm]
  linarith only [hp]

lemma affine_matrix {l : Corner4 → Label G} (hl : affine4 l) :
    affine4 (fun w => twistMatrix G χ U (l w)) := by
  intro w i j hij
  ext a b
  apply Int.cast_injective (α := ℝ)
  simp only [Matrix.add_apply,Int.cast_add,twist_entry,skew_eq]
  have he (x y) := congrFun (congrFun (affine_form G χ U hl w i j hij) x) y
  simp only [Pi.add_apply] at he
  linarith only [he (axis a 1) (axis b 1),he (axis b 1) (axis a 1)]

variable {f : G.Space → ℂ}

theorem joint (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (u : Corner4 → Act G χ) (l : Corner4 → Label G) (hl : affine4 l) :
    Twist.Joint (fun w => twistMatrix G χ U (l w)) (fun w => twistForm G χ U (l w))
      (fun _ => twistPhase G χ U) (fun w => Fmode G f χ U (u w) (l w)) :=
  ⟨fun w => conditions G χ U hf hb (u w) (l w),affine_matrix G χ U hl,
    affine_form G χ U hl,fun _ _ _ _ _ => rfl⟩

theorem quadratic_joint (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (u : Corner4 → Act G χ) (l : Corner4 → Label G) (hl : affine4 l) :
    Twist.QuadraticJoint (fun w => twistMatrix G χ U (l w)) (fun w => twistForm G χ U (l w))
      (fun _ => twistPhase G χ U) (fun w => Fmode G f χ U (u w) (l w)) :=
  (joint G χ U hf hb u l hl).quadratic

#print axioms joint
#print axioms quadratic_joint

end Cyclic.Sharp.Vertical.Mode
end
