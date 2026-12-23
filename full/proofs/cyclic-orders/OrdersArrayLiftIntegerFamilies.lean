import OrdersRadixReadRows
import OrdersArrayLiftBundle

/-! For a family of lattice corrections, record integrality
of the ordinary polynomial coefficients. This is stronger
than integrality at the individual integer sites. -/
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


lemma IntegralPoly.neg (h : IntegralPoly P) : IntegralPoly (-P) := by
  intro a
  obtain ⟨z,hz⟩ := h a
  exact ⟨-z,by rw [coeff_neg,Int.cast_neg,hz]⟩

lemma IntegralPoly.fixed (h : IntegralPoly P) : rounded P = P := by
  ext t
  obtain ⟨z,hz⟩ := h t
  rw [rounded_coeff,hz,round_intCast]

def IntegerFamily (X : Sample m → Vec d) : Prop :=
  ∀ a, ∃ P : MvPolynomial (Fin m) ℝ, IntegralPoly P ∧ ∀ z, eval z P = X z a

lemma IntegerFamily.constant {x : Vec d} (hx : Nil.integral x) :
    IntegerFamily (m:=m) (fun _ => x) := by
  intro a
  obtain ⟨b,hb⟩ := hx a
  exact ⟨_,IntegralPoly.const b,fun z => by simp only [eval_C,hb]⟩

theorem IntegerFamily.at_site (h : IntegerFamily X) {z : Sample m} (hz : Nil.integral z) :
    Nil.integral (X z) := by
  intro a
  obtain ⟨P,hP,he⟩ := h a
  have hh := rounded_integral hz P
  rwa [hP.fixed,he] at hh

lemma IntegerFamily.sub (h : IntegerFamily X) (h' : IntegerFamily Y) :
    IntegerFamily (fun z => X z - Y z) := by
  intro a
  obtain ⟨P,hp,he⟩ := h a
  obtain ⟨Q,hq,hf⟩ := h' a
  exact ⟨P + -Q,hp.add hq.neg,fun z => by
    simp only [map_add,map_neg,he,hf,Pi.sub_apply,sub_eq_add_neg]⟩

#print axioms IntegralPoly.neg
#print axioms IntegralPoly.fixed
#print axioms IntegerFamily.constant
#print axioms IntegerFamily.at_site
#print axioms IntegerFamily.sub

end Cyclic.Orders.Joint.ArrayLift
end
