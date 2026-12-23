import OrdersRectifyAlgebra

/-! Outside a small exceptional set, any two increments at a fixed
shift agree up to an admissible error. The pointwise orders may
depend on the full pair. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]

def inc (D : X → G) (x y : X) := D (x+y)-D y

def Pass (π : E →+ G) (M : ℕ) (R : ℝ) (D : X → G) (x y : X) :=
  Admissible π M R (defect D x y)

def twice (M : ℕ) (R : ℝ) := (M:ℝ)*R+M*R

omit [NormedSpace ℝ E] in
theorem increments (v : I → X) {x : X} (hx : Shift v x)
    (D : X → G) (h : pr (fun z : I × I => ¬ Pass π M R D (v z.1) (v z.2)) ≤ 1/100) :
    ∃ a : G, pr (fun i => ¬ Admissible π (M*M) (twice M R) (a-inc D x (v i))) ≤ 1/20 := by
  let e := fun u w => if Pass π M R D u w then (0:ℤ) else 1
  have he (u w) : e u w ≠ 0 ↔ ¬ Pass π M R D u w := by
    simp [e]
  have hh : pr (fun z : I × I => e (v z.1) (v z.2) ≠ 0) ≤ 1/100 := by
    simp_rw [he]
    exact h
  have ha := moved v hx e hh
  have hb : pr (fun z : I × I => e (x+v z.2) (v z.1) ≠ 0) ≤ 1/50 :=
    (Cube.pr_equiv (Equiv.prodComm _ _) _).le.trans ha
  have H : pr (fun z : I × I => ¬ Admissible π (M*M) (twice M R)
      (inc D x (v z.1)-inc D x (v z.2))) ≤ 1/20 := by
    refine le_trans (Cube.pr_mono ?_) ((Cube.union_bound _ _).trans
      ((add_le_add ha hb).trans (by norm_num)))
    intro z hz
    by_contra h'
    simp only [he,not_or,not_not] at h'
    apply hz
    have hs := Admissible.sub h'.1 h'.2
    unfold defect at hs
    rw [add_right_comm x (v z.2) (v z.1)] at hs
    convert hs using 1 <;> first | rfl | (unfold inc; abel)
  obtain ⟨i,hi⟩ := high_row (fun i j => Admissible π (M*M) (twice M R)
      (inc D x (v i)-inc D x (v j))) H
  exact ⟨inc D x (v i),hi⟩

#print axioms increments
end Cyclic.Orders.Joint.Gradient
end
