import OrdersArrayLiftObservationDecoder
import OrdersCoordExp

/-! Allow the full sample degree before conjugation.
A linear combination of numerical coordinates therefore
supplies one unit of degree regardless of the coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}
open Rebase (Low ClockTriple word visit)
variable {e N p L : ℕ} {H : Model e} {φ : Vec d → Vec e} {a b c : Vec d}
  {R : Sample m → Vec e → Vec d} {F : Vec d → ℂ}
variable {f : Sample m → ℝ}


def fullGrading (m : ℕ) : Nil.Grading (Sample m) where
  deg k := Depth 0 k
  const c := ⟨C c,Or.inr (by simp),fun y => by rw [eval_C]⟩
  mono := fun h hf => hf.weaken le_rfl h
  add := fun hf hg => hf.add hg
  mul := fun hf hg => hf.mul hg

lemma depth_variable (i : Fin m) : Depth 0 1 (fun y : Sample m => y i) :=
  ⟨MvPolynomial.X i,Or.inr (by simp),fun y => by rw [eval_X]⟩

lemma filtered_constant (G : Model d) (x : Vec d) :
    Filtered G.w 0 (m:=m) (fun _ => x) :=
  fun a => ⟨C (x a),Or.inr (by simp),fun y => by rw [eval_C]⟩

def sampleLine (c : ℝ) (u : Sample m) (z : Sample m) := c + ∑ i, u i*z i

theorem depth_line (c : ℝ) (u : Sample m) : Depth 0 1 (sampleLine c u) := by
  have hc : Depth (m:=m) 0 1 (fun _ => c) := (fullGrading m).const c
  apply hc.add
  exact (fullGrading m).sum (f:=fun i z => u i*z i)
    (fun i _ => (depth_variable i).scale (u i))

#print axioms depth_variable
#print axioms filtered_constant
#print axioms depth_line

end Cyclic.Orders.Joint.ArrayLift
end
