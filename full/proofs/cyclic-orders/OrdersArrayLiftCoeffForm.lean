import OrdersArrayLiftConjugateMetric
import OrdersShearOrderedLaw

/-! Each sample coefficient is itself an integer polynomial
in the two input vectors. Convolution and substitution preserve
this property for all exponents, including the constant term. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {e : ℕ}


lemma IntForm.zero : IntForm (d:=d) (fun _ _ => 0) := by
  simpa only [Int.cast_zero] using IntForm.const (d:=d) 0

lemma IntForm.sum {ι : Type} (s : Finset ι) (f : ι → Vec d → Vec d → ℝ)
    (h : ∀ a, IntForm (f a)) :
    IntForm (fun x y => ∑ a ∈ s, f a x y) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact IntForm.zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

def CoeffForm (P : PolyExpr d m) : Prop :=
  ∀ t : Exponent m, IntForm (fun x y => coeff t (P x y))

lemma CoeffForm.const (c : ℤ) : CoeffForm (d:=d) (m:=m) (fun _ _ => C (c:ℝ)) := by
  intro t
  obtain ⟨z,hz⟩ := IntegralPoly.const c t
  simp only [hz]
  exact IntForm.const z

lemma CoeffForm.add {P Q : PolyExpr d m} (hp : CoeffForm P) (hq : CoeffForm Q) :
    CoeffForm (fun x y => P x y + Q x y) := by
  intro t
  simp only [coeff_add]
  exact (hp t).add (hq t)

lemma CoeffForm.mul {P Q : PolyExpr d m} (hp : CoeffForm P) (hq : CoeffForm Q) :
    CoeffForm (fun x y => P x y * Q x y) := by
  intro t
  simp only [coeff_mul]
  exact IntForm.sum (antidiagonal t)
    (fun a x y => coeff a.1 (P x y) * coeff a.2 (Q x y))
    (fun a => (hp a.1).mul (hq a.2))

theorem IntForm.expand {f : Vec d → Vec d → ℝ} (h : IntForm f)
    {P Q : Fin d → PolyExpr e m} (hp : ∀ a, CoeffForm (P a)) (hq : ∀ a, CoeffForm (Q a)) :
    ∃ R : PolyExpr e m, CoeffForm R ∧ ∀ x y z,
      eval z (R x y) = f (fun a => eval z (P a x y)) (fun a => eval z (Q a x y)) := by
  induction h with
  | left a => exact ⟨_,hp a,fun _ _ _ => rfl⟩
  | right a => exact ⟨_,hq a,fun _ _ _ => rfl⟩
  | const c => exact ⟨_,CoeffForm.const c,fun _ _ _ => by rw [eval_C]⟩
  | add _ _ ih ig =>
    obtain ⟨R,hr,he⟩ := ih
    obtain ⟨S,hs,he'⟩ := ig
    exact ⟨_,hr.add hs,fun x y z => by rw [map_add,he,he']⟩
  | mul _ _ ih ig =>
    obtain ⟨R,hr,he⟩ := ih
    obtain ⟨S,hs,he'⟩ := ig
    exact ⟨_,hr.mul hs,fun x y z => by rw [map_mul,he,he']⟩

#print axioms IntForm.zero
#print axioms IntForm.sum
#print axioms CoeffForm.const
#print axioms CoeffForm.add
#print axioms CoeffForm.mul
#print axioms IntForm.expand

end Cyclic.Orders.Joint.ArrayLift
end
