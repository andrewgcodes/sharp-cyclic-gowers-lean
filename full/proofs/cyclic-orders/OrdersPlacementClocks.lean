import OrdersPlacementCenter

/-! Each rounded row gives one additional character. Its
integer correction is a lift of the zero character. Stack
these with the original clocks before any affine placement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Placement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
variable {m n : ℕ} {R x y : Vec m} {c s t δ : ℝ}
open NearFour (AffineLift)
variable {H : Type} [AddCommGroup H] {u : H → Vec m}


lemma rounded_integral (R : Vec m) (hx : Nil.integral x) :
    ∃ a : ℤ, roundedRow R x = a := by
  choose z hz using hx
  refine ⟨∑ i, round (R i) * z i,?_⟩
  simp only [roundedRow,hz,Int.cast_sum,Int.cast_mul]

lemma rounded_defect (R x y z : Vec m) :
    roundedRow R (x+y-z) = roundedRow R x + roundedRow R y - roundedRow R z := by
  simp only [roundedRow,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib]

lemma clock_affine (hu : AffineLift u) (W : Fin n → Vec m) :
    AffineLift (fun a i => clock (W i) (u a)) := by
  intro a b i
  obtain ⟨l,hl⟩ := rounded_integral (W i) (hu a b)
  rw [rounded_defect] at hl
  refine ⟨l - round (roundedRow (W i) (u a)) - round (roundedRow (W i) (u b))
      + round (roundedRow (W i) (u (a+b))),?_⟩
  simp only [Pi.sub_apply,Pi.add_apply,clock,Int.cast_add,Int.cast_sub]
  linarith only [hl]

lemma adjust_affine (W : Fin n → Vec m) (v : Vec n) (u : H → Vec m) :
    AffineLift (fun a i => (adjust (W i) (u a) (v i) : ℝ)) := by
  intro a b i
  exact ⟨adjust (W i) (u a) (v i) + adjust (W i) (u b) (v i) -
    adjust (W i) (u (a+b)) (v i),by simp only [Pi.sub_apply,Pi.add_apply,
      Int.cast_sub,Int.cast_add]⟩

def stack (W : Fin n → Vec m) (v : Vec n) (x : Vec m) : Vec (m+(n+n)) :=
  Fin.append x (Fin.append (fun i => clock (W i) x)
    (fun i => (adjust (W i) x (v i) : ℝ)))

theorem stack_affine (hu : AffineLift u) (W : Fin n → Vec m) (v : Vec n) :
    AffineLift (fun a => stack W v (u a)) :=
  hu.append ((clock_affine hu W).append (adjust_affine W v u))

#print axioms rounded_integral
#print axioms rounded_defect
#print axioms clock_affine
#print axioms adjust_affine
#print axioms stack_affine

end Cyclic.Orders.Joint.Placement
end
