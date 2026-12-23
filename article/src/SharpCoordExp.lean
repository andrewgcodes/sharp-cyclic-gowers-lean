import SharpCoordExpPoly

/-! Polynomial continuation from natural powers identifies the chart
with genuine one-parameter subgroups on all real lines. -/
noncomputable section
namespace Cyclic.Coord.Model
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

private lemma exp_line_nat (x : Vec d) (m n : ℕ) :
    G.exp (((m:ℝ) + n) • x) = G.mul (G.exp ((m:ℝ) • x)) (G.exp ((n:ℝ) • x)) := by
  rw [← Nat.cast_add,G.exp_nat,G.exp_nat,G.exp_nat,G.pow_add]

private lemma exp_line_left (x : Vec d) (s : ℝ) (n : ℕ) :
    G.exp ((s + n) • x) = G.mul (G.exp (s • x)) (G.exp ((n:ℝ) • x)) := by
  funext i
  refine realCurve_ext
    (f := fun t => G.exp ((t+n) • x) i)
    (g := fun t => G.mul (G.exp (t • x)) (G.exp ((n:ℝ) • x)) i)
    (G.exp_curve x (realCurve.add realCurve_id (realCurve.const n)) i)
    (realCurve.prod (G := G) (p := fun t => G.exp (t • x))
      (q := fun _ => G.exp ((n:ℝ) • x)) (G.exp_curve x realCurve_id)
      (fun _ => realCurve.const _) i) ?_ s
  exact fun m => congrFun (G.exp_line_nat x m n) i

theorem exp_line (x : Vec d) (s t : ℝ) :
    G.exp ((s+t) • x) = G.mul (G.exp (s • x)) (G.exp (t • x)) := by
  funext i
  refine realCurve_ext
    (f := fun u => G.exp ((s+u) • x) i)
    (g := fun u => G.mul (G.exp (s • x)) (G.exp (u • x)) i)
    (G.exp_curve x (realCurve.add (realCurve.const s) realCurve_id) i)
    (realCurve.prod (G := G) (p := fun _ => G.exp (s • x))
      (q := fun u => G.exp (u • x)) (fun _ => realCurve.const _)
      (G.exp_curve x realCurve_id) i) ?_ t
  exact fun n => congrFun (G.exp_line_left x s n) i

theorem exp_log_line (x : Vec d) (t : ℝ) :
    G.exp (t • G.log x) = G.powerReal x t := by
  funext i
  have he : realCurve.deg 3 (fun t => G.powerReal x t i) := by
    simp only [powerReal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have term (a : ℝ) (k : ℕ) (hk : k ≤ 3) :
        realCurve.deg 3 (fun t => t^k * a) := by
      simpa only [id_eq,mul_comm a] using realCurve.mono hk
        (realCurve.scale a (realCurve.pow realCurve_id k))
    exact realCurve.add (realCurve.add
      (by simpa using term (G.log x i) 1 (by decide))
      (term (G.powerQuad x i) 2 (by decide))) (term (G.powerCubic x i) 3 le_rfl)
  refine realCurve_ext (G.exp_curve (G.log x) realCurve_id i) he ?_ t
  intro n
  simp only [id_eq,exp_nat,exp_log,powerReal_nat]

theorem exp_neg (x : Vec d) : G.exp (-x) = G.inv (G.exp x) := by
  have he := G.exp_line x 1 (-1)
  simp only [add_neg_cancel,zero_smul,exp_zero,one_smul,neg_smul] at he
  exact (G.inv_unique he.symm).symm

theorem log_inv (x : Vec d) : G.log (G.inv x) = -G.log x := by
  rw [← G.exp_log x,← G.exp_neg,G.log_exp,G.log_exp]

theorem exp_level (x : Vec d) (k : ℕ) : G.level k (G.exp x) ↔ G.level k x := by
  have he (y : Vec d) : G.level k (G.log y) ↔ G.level k y := by
    have h (l : ℕ) (hl : l ≤ k) (h0 : G.level k (G.log y)) : G.level l y := by
      induction l with
      | zero => exact fun _ hi => by omega
      | succ l ih =>
        intro i hi
        have h' := G.log_diff (y := 0) (show G.Agree l y 0 from ih (by omega))
          i (Nat.le_of_lt_succ hi)
        simpa only [h0 i (hi.trans_le hl),G.log_zero,Pi.zero_apply,sub_zero,eq_comm] using h'
    refine ⟨h k le_rfl,fun hy i hi => ?_⟩
    have h' := G.log_diff (y := 0) (show G.Agree k y 0 from hy) i hi.le
    simpa only [hy i hi,G.log_zero,Pi.zero_apply,sub_zero] using h'
  simpa only [G.log_exp] using (he (G.exp x)).symm

#print axioms expHomeo
#print axioms exp_line
#print axioms exp_log_line
#print axioms exp_deriv
#print axioms exp_level
end Cyclic.Coord.Model
