import SharpGowersPairSync
import SharpCoordShift

/-! The translated pair is a polynomial, periodic cycle on the new model.
The cubic terms in the top difference cancel identically. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


lemma sync_shift (g : Cycle G p) (h n : ℤ) : Sync G (g.path n) ((g.shift h).path n) := by
  rw [Sync,g.first,(g.shift h).first,g.shift_a]

lemma encode_shift (g : Cycle G p) (h n : ℤ) :
    encode G k (g.path n) ((g.shift h).path n) =
      put G k ((n:ℝ) • g.a) ((n:ℝ) • g.t h)
        ((n:ℝ) • g.b + (n:ℝ)^2 • g.c)
        ((n:ℝ) • ((g.shift h).u-g.u) + (n:ℝ)^2 • ((g.shift h).v-g.v)) := by
  rw [encode,g.first,g.middle,(g.shift h).middle,g.top,(g.shift h).top,g.shift_c,g.shift_w,
    ← g.shift_b]
  simp only [smul_sub]
  congr 1 <;> abel

lemma linear_curve (r : ℝ) : curveGrading.deg 1 (fun n => (n:ℝ)*r) := by
  simpa only [mul_comm r] using curveGrading.scale r curve_id

lemma quadratic_curve (r s : ℝ) :
    curveGrading.deg 2 (fun n => (n:ℝ)*r + (n:ℝ)^2*s) := by
  apply curveGrading.add (curveGrading.mono (by decide : 1 ≤ 2) (linear_curve r))
  simpa only [mul_comm s] using curveGrading.scale s (curveGrading.pow curve_id 2)

lemma encode_curve (g : Cycle G p) (h : ℤ) :
    (model G k).Curve (fun n => encode G k (g.path n) ((g.shift h).path n)) := by
  intro i
  change curveGrading.deg (wt G k i) (fun n => encode G k (g.path n) ((g.shift h).path n) i)
  simp only [encode_shift]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : G.w j = 1 ∨ G.w j = 2 ∨ G.w j = 3 := by
      have := G.positive j
      have := G.degree j
      omega
    rcases hj with hj | hj | hj <;>
      simp only [wt_left,put_left,point,V,s,Pi.add_apply,lift_apply,hj,Pi.smul_apply,smul_eq_mul] <;>
      norm_num
    · exact linear_curve _
    · exact linear_curve _
    · exact quadratic_curve _ _
  · simp only [wt_right,put_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact quadratic_curve _ _

def cycle (g : Cycle G p) (h : ℤ) : Cycle (model G k) p where
  path n := encode G k (g.path n) ((g.shift h).path n)
  curve := encode_curve G k g h
  zero := by simp [Cycle.zero,encode]
  periodic x y e := encode_equiv G k (sync_shift G g h x) (sync_shift G g h y)
    (g.periodic x y e) ((g.shift h).periodic x y e)

lemma cycle_path (g : Cycle G p) (h n : ℤ) :
    (cycle G k g h).path n =
      put G k ((n:ℝ) • g.a) ((n:ℝ) • g.t h)
        ((n:ℝ) • g.b + (n:ℝ)^2 • g.c)
        ((n:ℝ) • ((g.shift h).u-g.u) + (n:ℝ)^2 • ((g.shift h).v-g.v)) :=
  encode_shift G k g h n

#print axioms cycle

end Cyclic.Sharp.Balance.Pair
end
