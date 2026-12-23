import OrdersArrayLiftSampleLine

/-! Use the one-parameter subgroup of a fixed generator.
A real linear exponent has exactly the required filtration
degree, and at natural powers it gives the original word. -/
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


theorem filtered_power (G : Model d) (x : Vec d) (hf : Depth 0 1 f) :
    Filtered G.w 0 (fun z => G.powerReal x (f z)) := by
  intro i
  simp only [← G.exp_log_line]
  apply Nil.PolynomialOps.model_exp (fullGrading m) (G:=G)
    (p:=fun z => f z • G.log x)
  intro j
  simp only [Pi.smul_apply,smul_eq_mul]
  change Depth 0 (G.w j) (fun z => f z * G.log x j)
  simpa only [mul_comm (G.log x j)] using (hf.scale (G.log x j)).weaken le_rfl (G.positive j)

theorem filtered_sampleLine (G : Model d) (x : Vec d) (c : ℝ) (u : Sample m) :
    Filtered G.w 0 (fun z => G.powerReal x (sampleLine c u z)) :=
  filtered_power G x (depth_line c u)

lemma power_zero (G : Model d) (x : Vec d) : G.powerReal x 0 = 0 := by
  simpa only [Nat.cast_zero,Model.pow_zero] using G.powerReal_nat x 0

lemma power_neg (G : Model d) (x : Vec d) (t : ℝ) :
    G.powerReal x (-t) = G.inv (G.powerReal x t) := by
  rw [← G.exp_log_line,neg_smul,G.exp_neg,G.exp_log_line]

theorem power_difference (G : Model d) (x : Vec d) (i j : ℕ) :
    G.powerReal x ((i:ℝ)-j) = G.mul (G.pow x i) (G.inv (G.pow x j)) := by
  rw [sub_eq_add_neg,G.powerReal_add,power_neg,G.powerReal_nat,G.powerReal_nat]

#print axioms filtered_power
#print axioms filtered_sampleLine
#print axioms power_zero
#print axioms power_neg
#print axioms power_difference

end Cyclic.Orders.Joint.ArrayLift
end
