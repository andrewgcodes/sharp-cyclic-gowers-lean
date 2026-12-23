import OrdersArrayLiftTransport

/-! Require integer ordinary coefficients. Evaluation
on integer samples will then respect the lattice, and
the property is stable under addition and convolution. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial


def Whole (x : ℝ) := ∃ n : ℤ, x = n

lemma Whole.zero : Whole 0 := ⟨0,by simp⟩

lemma Whole.add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by rw [Int.cast_add]⟩

lemma Whole.mul {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by rw [Int.cast_mul]⟩

lemma Whole.sum {ι : Type} (s : Finset ι) {f : ι → ℝ} (hf : ∀ a, Whole (f a)) :
    Whole (∑ a ∈ s, f a) := by
  choose z hz using hf
  exact ⟨∑ a ∈ s, z a,by simp only [hz,Int.cast_sum]⟩

def IntegralPoly (P : MvPolynomial (Fin m) ℝ) := ∀ t, Whole (coeff t P)

variable {P Q : MvPolynomial (Fin m) ℝ}

lemma IntegralPoly.const (z : ℤ) : IntegralPoly (m:=m) (C (z:ℝ)) := by
  intro t
  rw [coeff_C]
  split
  · exact ⟨z,rfl⟩
  exact Whole.zero

lemma IntegralPoly.add (hp : IntegralPoly P) (hq : IntegralPoly Q) : IntegralPoly (P+Q) := by
  intro t
  rw [coeff_add]
  exact (hp t).add (hq t)

lemma IntegralPoly.mul (hp : IntegralPoly P) (hq : IntegralPoly Q) : IntegralPoly (P*Q) := by
  intro t
  rw [coeff_mul]
  exact Whole.sum _ fun a => (hp a.1).mul (hq a.2)

#print axioms Whole.zero
#print axioms Whole.add
#print axioms Whole.mul
#print axioms Whole.sum
#print axioms IntegralPoly.const
#print axioms IntegralPoly.add
#print axioms IntegralPoly.mul

end Cyclic.Orders.Joint.ArrayLift
end
