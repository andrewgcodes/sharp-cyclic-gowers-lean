import OrdersMenuPlane

/-! Collect coefficients by endpoint. In particular a sum of
differences remains supported on the same star after collecting
all cancellations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I V : Type} [Fintype I] [AddCommGroup V]

def Supported (A : I → Prop) (w : I → ℤ) := ∀ i, w i ≠ 0 → A i

omit [Fintype I] in
lemma Supported.sub {A : I → Prop} {u v : I → ℤ}
    (hu : Supported A u) (hv : Supported A v) : Supported A (u-v) := by
  intro i hi
  by_cases h : u i = 0
  · exact hv i (by simpa [h] using hi)
  exact hu i h

lemma cost_sub (u v : I → ℤ) : cost (u-v) ≤ cost u + cost v := by
  unfold cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,sub_eq_add_neg]
  simpa only [Int.natAbs_neg] using Int.natAbs_add_le (u i) (-v i)

lemma eval_diff (f : I → V) (u v : I → ℤ) :
    eval f (u-v) = eval f u - eval f v := by
  simp only [eval,Pi.sub_apply,sub_smul,sum_sub_distrib]

lemma eval_unit [DecidableEq I] (f : I → V) (i : I) :
    eval f (Pi.single i 1) = f i := by
  simp [eval,Pi.single_apply,ite_smul]

def step [DecidableEq I] (a b : I) : I → ℤ := Pi.single a 1 - Pi.single b 1

lemma step_zero [DecidableEq I] (a b : I) : ∑ i, step a b i = 0 := by
  simp [step,Pi.sub_apply,sum_sub_distrib,Pi.single_apply]

lemma step_cost [DecidableEq I] (a b : I) : cost (step a b) ≤ 2 := by
  have h (a : I) : cost (Pi.single a 1) = 1 := by
    simp [cost,Pi.single_apply,apply_ite Int.natAbs]
  exact (cost_sub _ _).trans (by rw [h,h])

omit [Fintype I] in
lemma step_domain [DecidableEq I] {A : I → Prop} {a b : I} (ha : A a) (hb : A b) :
    Supported A (step a b) := by
  have H (a : I) (h : A a) : Supported A (Pi.single a 1) := by
    intro i hi
    by_cases e : i = a
    · exact e.symm ▸ h
    simp [e] at hi
  exact (H a ha).sub (H b hb)

lemma eval_step [DecidableEq I] (f : I → V) (a b : I) :
    eval f (step a b) = f a - f b := by rw [step,eval_diff,eval_unit,eval_unit]

#print axioms eval_step
end Cyclic.Orders.Joint.Menu
end
