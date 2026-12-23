import OrdersCoordIdeal

/-! In exponential coordinates, the product of commuting elements is
their vector sum. In particular, every rational central subspace
determines an ideal and a connected normal subgroup. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Filter
open scoped Topology
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

variable {x y : Vec d}

private lemma contracted_nat (h : G.logMul x y = G.logMul y x) (n : ℕ) :
    G.contracted x y (n:ℝ) = (n:ℝ) • G.logMul x y := by
  have hc : Commute (G.ofVec (G.exp x)) (G.ofVec (G.exp y)) :=
    congrArg G.ofVec (by simpa only [G.exp_logMul] using congrArg G.exp h :
      G.mul (G.exp x) (G.exp y) = G.mul (G.exp y) (G.exp x))
  have he : G.mul (G.pow (G.exp x) n) (G.pow (G.exp y) n) =
      G.pow (G.mul (G.exp x) (G.exp y)) n := by
    apply G.ofVec.injective
    rw [G.ofVec_pow]
    change G.ofVec (G.pow (G.exp x) n) * G.ofVec (G.pow (G.exp y) n) =
      (G.ofVec (G.exp x) * G.ofVec (G.exp y))^n
    rw [G.ofVec_pow,G.ofVec_pow,hc.mul_pow]
  rw [contracted,G.exp_nat,G.exp_nat,he,G.log_pow,logMul]

lemma contracted_commuting (h : G.logMul x y = G.logMul y x) (t : ℝ) :
    G.contracted x y t = t • G.logMul x y := by
  funext i
  have h1 : realCurve.deg 1 (fun t : ℝ => (t • G.logMul x y) i) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    simpa only [id_eq,mul_comm (G.logMul x y i)] using
      realCurve.scale (G.logMul x y i) realCurve_id
  exact realCurve_ext (G.contracted_degree x y i) h1
    (fun n => congrFun (G.contracted_nat h n) i) t

theorem logMul_of_commute (h : G.logMul x y = G.logMul y x) : G.logMul x y = x+y := by
  have h1 : HasDerivAt (G.contracted x y) (G.logMul x y) 0 := by
    rw [show G.contracted x y = (fun t : ℝ => t • G.logMul x y) from
      funext (G.contracted_commuting h)]
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (G.logMul x y)
  exact h1.unique (G.contracted_deriv x y)

theorem exp_add_of_commute (h : G.mul (G.exp x) (G.exp y) = G.mul (G.exp y) (G.exp x)) :
    G.exp (x+y) = G.mul (G.exp x) (G.exp y) := by
  rw [← G.logMul_of_commute (x := x) (y := y) (congrArg G.log h),G.exp_logMul]

theorem ideal_of_central {W : Submodule ℚ (VecQ d)}
    (hc : ∀ x y, y ∈ realSpace W → G.logMul x y = G.logMul y x) : G.ideal W := by
  apply G.ideal_of_conj
  · intro x hx y hy
    rw [G.logMul_of_commute (hc _ _ hy)]
    exact (realSpace W).add_mem hx hy
  intro x y hy
  rw [hc x y hy,G.logMul_assoc,G.logMul_neg,G.logMul_zero]
  exact hy

theorem ideal_of_central_exp {W : Submodule ℚ (VecQ d)}
    (hc : ∀ x y, y ∈ realSpace W → G.mul x (G.exp y) = G.mul (G.exp y) x) :
    G.ideal W :=
  G.ideal_of_central fun x y hy => congrArg G.log (hc (G.exp x) y hy)

#print axioms logMul_of_commute
#print axioms ideal_of_central
#print axioms ideal_of_central_exp
end Cyclic.Orders.Nil.Model
