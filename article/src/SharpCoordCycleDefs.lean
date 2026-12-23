import SharpBalanceDefs

/-! Coefficients of a normalized degree-three polynomial cycle. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

lemma curve_id : curveGrading.deg 1 (fun n : ℤ => (n:ℝ)) :=
  ⟨Polynomial.X,by simp,by simp⟩

lemma curve_shift {f : ℤ → Vec d} (hf : G.Curve f) (h : ℤ) :
    G.Curve (fun n => f (n+h)) := by
  intro i
  obtain ⟨q,hq,he⟩ := hf i
  have ht : curveGrading.deg 1 (fun n : ℤ => ((n+h:ℤ):ℝ)) := by
    simp only [Int.cast_add]
    exact curveGrading.add curve_id (curveGrading.const h)
  simp only [he]
  exact curveGrading.eval ht q hq

namespace Cycle
variable (g : Cycle G p)

def a := part G 1 (lead 1 g.path)
def c := (2:ℝ)⁻¹ • part G 2 (lead 2 g.path)
def b := part G 2 (g.path 1) - g.c
def w := (6:ℝ)⁻¹ • part G 3 (lead 3 g.path)
def v := (2:ℝ)⁻¹ • part G 3 (lead 2 g.path) - (3:ℝ) • g.w
def u := part G 3 (g.path 1) - g.v - g.w

lemma lead_one : part G 1 (lead 1 g.path) = g.a := rfl
lemma lead_two : part G 2 (lead 2 g.path) = (2:ℝ) • g.c :=
  (smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) _).symm
lemma lead_three : part G 3 (lead 3 g.path) = (6:ℝ) • g.w :=
  (smul_inv_smul₀ (by norm_num : (6:ℝ) ≠ 0) _).symm

def t (h : ℤ) := (2*(h:ℝ)) • g.c -
    C G (Ext.rep (Ext.torus ((h:ℝ) • g.a))) g.a - C G g.a (realZ (Ext.floorTuple ((h:ℝ) • g.a)))

end Cycle
#print axioms curve_shift
end Cyclic.Sharp.Balance
