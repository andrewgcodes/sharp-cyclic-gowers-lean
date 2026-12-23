import OrdersCoordExpPow

/-! The logarithm is triangular by weights. Correct one layer
at each step to obtain its smooth global inverse. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Jet
lemma pow_agree {k : ℕ} {x y : Vec d} (h : G.Agree k x y) (n : ℕ) :
    G.Agree k (G.pow x n) (G.pow y n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact G.mul_agree ih h

lemma pow_diff {k : ℕ} {x y : Vec d} (h : G.Agree k x y) (n : ℕ) (i : Fin d) (hi : G.w i ≤ k) :
    G.pow x n i - G.pow y n i = n*(x i - y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := G.cross_congr (G.law i)
      (x := G.pow x n) (x' := G.pow y n) (y := x) (y' := y)
      (fun j hj => G.pow_agree h n j (hj.trans_le hi)) (fun j hj => h j (hj.trans_le hi))
    rw [G.pow_succ,G.pow_succ,Nat.cast_succ]
    linarith

@[simp] lemma zero_pow_model (n : ℕ) : G.pow 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [G.pow_succ,G.mul_zero,ih]


@[simp] theorem log_zero : G.log 0 = 0 := by simp [log,zero_pow_model]

lemma log_diff {k : ℕ} {x y : Vec d} (h : G.Agree k x y) (i : Fin d) (hi : G.w i ≤ k) :
    G.log x i - G.log y i = x i - y i := by
  simp only [log,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sum_sub_distrib,← mul_sub,
    G.pow_diff h _ _ hi,← _root_.mul_assoc,← sum_mul,logWeight_sum,one_mul]

/-- Iterate the triangular correction x ↦ x + (u - log x). -/
def liftLog (u : Vec d) : ℕ → Vec d
  | 0 => 0
  | n + 1 => liftLog u n + (u - G.log (liftLog u n))

lemma liftLog_agree (u : Vec d) (k : ℕ) : G.Agree k (G.log (G.liftLog u k)) u := by
  induction k with
  | zero => exact fun _ hi => by omega
  | succ k ih =>
    have hh : G.Agree k (G.liftLog u (k+1)) (G.liftLog u k) := by
      intro i hi
      rw [liftLog,Pi.add_apply,Pi.sub_apply,ih i hi,sub_self,add_zero]
    intro i hi
    have h := G.log_diff hh i (Nat.le_of_lt_succ hi)
    have he : G.liftLog u (k+1) i = G.liftLog u k i + (u i - G.log (G.liftLog u k) i) := rfl
    linarith

def exp (u : Vec d) : Vec d := G.liftLog u (G.step+1)

@[simp] theorem log_exp (u : Vec d) : G.log (G.exp u) = u :=
  funext fun i => G.liftLog_agree u (G.step+1) i (Nat.lt_succ_of_le (G.degree i))

theorem log_injective : Function.Injective G.log := by
  intro x y h
  have he (k : ℕ) : G.Agree k x y := by
    induction k with
    | zero => exact fun _ hi => by omega
    | succ k ih =>
      intro i hi
      have e := G.log_diff ih i (Nat.le_of_lt_succ hi)
      rw [h,sub_self] at e
      exact sub_eq_zero.mp e.symm
  exact funext fun i => he (G.step+1) i (Nat.lt_succ_of_le (G.degree i))

@[simp] theorem exp_log (x : Vec d) : G.exp (G.log x) = x :=
  G.log_injective (G.log_exp _)

@[simp] theorem exp_zero : G.exp 0 = 0 := G.log_injective (by simp)

lemma smooth_power (n : ℕ) : ContDiff ℝ ∞ (fun x => G.pow x n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact G.smooth_M.comp (ih.prodMk contDiff_id)

lemma smooth_log : ContDiff ℝ ∞ G.log :=
  ContDiff.sum (f := fun n x => G.logWeight n • G.pow x n)
    (fun n _ => (G.smooth_power n).const_smul _)

lemma smooth_exp : ContDiff ℝ ∞ G.exp := by
  have h (k : ℕ) : ContDiff ℝ ∞ (fun u => G.liftLog u k) := by
    induction k with
    | zero => exact contDiff_const
    | succ k ih => exact ih.add (contDiff_id.sub (G.smooth_log.comp ih))
  exact h (G.step+1)

def expHomeo : Vec d ≃ₜ Vec d where
  toFun := G.exp
  invFun := G.log
  left_inv := G.log_exp
  right_inv := G.exp_log
  continuous_toFun := G.smooth_exp.continuous
  continuous_invFun := G.smooth_log.continuous

lemma D_power (n : ℕ) (u : Vec d) : D (fun x => G.pow x n) 0 u = (n:ℝ) • u := by
  induction n with
  | zero => simp only [pow_zero,D_const,Nat.cast_zero,zero_smul]
  | succ n ih =>
    change D (G.M ∘ (fun x => (G.pow x n,id x))) 0 u = _
    rw [D_comp G.smooth_M ((G.smooth_power n).prodMk contDiff_id),
      D_pair (G.smooth_power n) contDiff_id,ih,D_id]
    simp only [zero_pow_model,id_eq,Nat.cast_succ,add_smul,one_smul]
    exact G.D_mul _ _

theorem log_deriv : HasFDerivAt G.log (ContinuousLinearMap.id ℝ _) 0 := by
  have hp (n : ℕ) : HasFDerivAt (fun x => G.pow x n)
      ((n:ℝ) • ContinuousLinearMap.id ℝ (Vec d)) 0 := by
    have he : fderiv ℝ (fun x => G.pow x n) 0 = (n:ℝ) • ContinuousLinearMap.id ℝ (Vec d) :=
      ContinuousLinearMap.ext (G.D_power n)
    rw [← he]
    exact (diff (G.smooth_power n) _).hasFDerivAt
  have h := HasFDerivAt.fun_sum (x := (0 : Vec d)) (u := range (G.step+2))
    (A := fun n x => G.logWeight n • G.pow x n)
    (A' := fun n => G.logWeight n • (n:ℝ) • ContinuousLinearMap.id ℝ (Vec d))
    (fun n _ => (hp n).const_smul (G.logWeight n))
  simp only [smul_smul,← Finset.sum_smul,G.logWeight_sum,one_smul] at h
  exact h

theorem exp_deriv : HasFDerivAt G.exp (ContinuousLinearMap.id ℝ _) 0 := by
  have he : G.log ∘ G.exp = id := funext G.log_exp
  have h (u : Vec d) : D G.exp 0 u = u := by
    have h := D_comp G.smooth_log G.smooth_exp 0 u
    rw [he,D_id,exp_zero] at h
    simp only [D,G.log_deriv.fderiv,ContinuousLinearMap.id_apply] at h
    exact h.symm
  have e : fderiv ℝ G.exp 0 = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext h
  rw [← e]
  exact (diff G.smooth_exp 0).hasFDerivAt

lemma exp_nat (x : Vec d) (n : ℕ) : G.exp ((n:ℝ) • x) = G.pow (G.exp x) n := by
  apply G.log_injective
  rw [G.log_exp,G.log_pow,G.log_exp]

#print axioms expHomeo
#print axioms log_deriv
#print axioms exp_deriv
#print axioms exp_nat
end Cyclic.Orders.Nil.Model
