import OrdersArrayLiftIntegral

/-! The multiplication polynomials of a model with
integer coordinate formulas preserve ordinary integer
coefficients. No inference from a bound on a finite set
of integer samples is required. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial


inductive IntForm : (Vec d → Vec d → ℝ) → Prop
  | left (a : Fin d) : IntForm (fun x _ => x a)
  | right (a : Fin d) : IntForm (fun _ y => y a)
  | const (z : ℤ) : IntForm (fun _ _ => z)
  | add {f g} : IntForm f → IntForm g → IntForm (fun x y => f x y + g x y)
  | mul {f g} : IntForm f → IntForm g → IntForm (fun x y => f x y * g x y)

def IntegerLaw (G : Model d) := ∀ a, IntForm (fun x y => G.mul x y a)

lemma IntForm.substitute {f : Vec d → Vec d → ℝ} (h : IntForm f)
    {P Q : Fin d → MvPolynomial (Fin m) ℝ}
    (hp : ∀ a, IntegralPoly (P a)) (hq : ∀ a, IntegralPoly (Q a)) :
    ∃ R : MvPolynomial (Fin m) ℝ, IntegralPoly R ∧
      ∀ z, eval z R = f (fun a => eval z (P a)) (fun a => eval z (Q a)) := by
  induction h with
  | left a => exact ⟨_,hp a,fun _ => rfl⟩
  | right a => exact ⟨_,hq a,fun _ => rfl⟩
  | const c => exact ⟨_,IntegralPoly.const c,fun _ => by rw [eval_C]⟩
  | add _ _ ih ig =>
    obtain ⟨R,hr,he⟩ := ih
    obtain ⟨S,hs,he'⟩ := ig
    exact ⟨R+S,hr.add hs,fun z => by rw [map_add,he,he']⟩
  | mul _ _ ih ig =>
    obtain ⟨R,hr,he⟩ := ih
    obtain ⟨S,hs,he'⟩ := ig
    exact ⟨R*S,hr.mul hs,fun z => by rw [map_mul,he,he']⟩

variable (G : Model d)

theorem integral_component {x : Vec (dim G m)} (hx : Nil.integral x) (a : Fin d) :
    IntegralPoly (component G m x a) := by
  intro t
  by_cases ht : 1 + Finsupp.degree t ≤ G.w a
  · let u : Coeff G.w m 1 := ⟨(a,t),ht⟩
    have he : coeff t (component G m x a) = x (key G m u) := lookup G m x u
    rw [he]
    exact hx _
  have hz := outside G ((pack G m).symm x) a t ht
  unfold component
  rw [hz]
  exact Whole.zero

theorem closed_of_integer (h : IntegerLaw G) (m : ℕ) : Closed G m := by
  intro x y hx hy i
  obtain ⟨R,hr,he⟩ := (h (letter G m i)).substitute
    (integral_component G hx) (integral_component G hy)
  have hh : component G m (join G m x y) (letter G m i) = R := by
    apply MvPolynomial.funext
    intro z
    simp only [component_eval,value_join,he]
  rw [← component_at G m (join G m x y) i,hh]
  exact hr _

#print axioms IntForm.substitute
#print axioms integral_component
#print axioms closed_of_integer

end Cyclic.Orders.Joint.ArrayLift
end
