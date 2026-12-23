import OrdersArrayLiftOrigin

/-! Allow all ordinary sample monomials of degree at
most k. The coefficient at sample degree j is a polynomial
in the live integer parameter of degree at most k minus j. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (curveGrading)
open Finsupp (degree)
variable {l : ℕ}


abbrev Series (m : ℕ) := ℤ → MvPolynomial (Fin m) ℝ

def JointDegree (k : ℕ) (P : Series m) :=
  (∀ x, (P x).totalDegree ≤ k) ∧
  ∀ t : Exponent m, curveGrading.deg (k-degree t) (fun x => coeff t (P x))

variable {P Q : Series m}

lemma JointDegree.fixed {R : MvPolynomial (Fin m) ℝ} (h : R.totalDegree ≤ k) :
    JointDegree k (fun _ => R) :=
  ⟨fun _ => h,fun t => curveGrading.const (coeff t R)⟩

lemma JointDegree.mono (h : JointDegree k P) (hl : k ≤ l) : JointDegree l P :=
  ⟨fun x => (h.1 x).trans hl,fun t => curveGrading.mono (Nat.sub_le_sub_right hl _) (h.2 t)⟩

lemma JointDegree.add (hp : JointDegree k P) (hq : JointDegree k Q) :
    JointDegree k (fun x => P x + Q x) := by
  refine ⟨fun x => (totalDegree_add _ _).trans (max_le (hp.1 x) (hq.1 x)),?_⟩
  intro t
  simp only [coeff_add]
  exact curveGrading.add (hp.2 t) (hq.2 t)

lemma JointDegree.term (hp : JointDegree k P) (hq : JointDegree l Q)
    {a b t : Exponent m} (he : a+b=t) :
    curveGrading.deg (k+l-degree t) (fun x => coeff a (P x) * coeff b (Q x)) := by
  by_cases ha : k < degree a
  · have h (x) : coeff a (P x) = 0 := coeff_eq_zero_of_totalDegree_lt ((hp.1 x).trans_lt ha)
    simp only [h,zero_mul]
    exact curveGrading.const 0
  by_cases hb : l < degree b
  · have h (x) : coeff b (Q x) = 0 := coeff_eq_zero_of_totalDegree_lt ((hq.1 x).trans_lt hb)
    simp only [h,mul_zero]
    exact curveGrading.const 0
  exact curveGrading.mono (by have := degree_split he; omega)
    (curveGrading.mul (hp.2 a) (hq.2 b))

lemma JointDegree.mul (hp : JointDegree k P) (hq : JointDegree l Q) :
    JointDegree (k+l) (fun x => P x * Q x) := by
  refine ⟨fun x => (totalDegree_mul _ _).trans (Nat.add_le_add (hp.1 x) (hq.1 x)),?_⟩
  intro t
  simp only [coeff_mul]
  exact curveGrading.sum (s:=antidiagonal t)
    (f:=fun a x => coeff a.1 (P x) * coeff a.2 (Q x))
    fun a ha => hp.term hq (mem_antidiagonal.mp ha)

#print axioms JointDegree.fixed
#print axioms JointDegree.mono
#print axioms JointDegree.add
#print axioms JointDegree.term
#print axioms JointDegree.mul

end Cyclic.Orders.Joint.ArrayLift
end
