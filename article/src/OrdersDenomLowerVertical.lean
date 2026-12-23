import OrdersDenomLowerAxis
import OrdersCoordExpRat

/-! Conjugation of the polynomial subgroup acts by translation. The
subgroup of vertical coefficients cut out by H is stable under every
translation arising as the time of an element of H. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

namespace Rigidity

def point (a : Vec (m*r)) (P : Coeff m r) := (model m r).ofVec (pack (⟨a,P⟩ : Elt m r))

def poly (P : Coeff m r) := point (0 : Vec (m*r)) P

lemma point_mul (a b : Vec (m*r)) (P Q : Coeff m r) :
    point a P * point b Q = point (a+b) (shift P b + Q) :=
  congrArg (model m r).ofVec (pack_mul (⟨a,P⟩ : Elt m r) ⟨b,Q⟩)

@[simp] lemma poly_zero : poly (0 : Coeff m r) = 1 := by
  apply (model m r).ofVec.injective
  change pack (⟨0,0⟩ : Elt m r) = 0
  funext i; revert i
  refine keys ?_
  intro s
  rw [pack_key]
  cases s <;> rfl

lemma point_poly (a : Vec (m*r)) (P Q : Coeff m r) :
    point a P * poly Q = point a (P + Q) := by
  rw [poly,point_mul,shift_zero,add_zero]

lemma poly_add (P Q : Coeff m r) : poly (P + Q) = poly P * poly Q :=
  (point_poly 0 P Q).symm

lemma poly_neg (P : Coeff m r) : poly (-P) = (poly P)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← poly_add,neg_add_cancel,poly_zero]

lemma poly_sub (P Q : Coeff m r) : poly (P - Q) = poly P * (poly Q)⁻¹ := by
  rw [sub_eq_add_neg,poly_add,poly_neg]

lemma poly_conj (a : Vec (m*r)) (P Q : Coeff m r) :
    (point a Q)⁻¹ * poly P * point a Q = poly (shift P a) := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,point_poly,poly,point_mul,zero_add,add_comm (shift P a)]

lemma point_surjective (x : (model m r).Point) :
    ∃ (a : Vec (m*r)) (P : Coeff m r), point a P = x := by
  obtain ⟨y,rfl⟩ := (model m r).ofVec.surjective x
  exact ⟨_,_,congrArg (model m r).ofVec (pack_read m r y)⟩

variable (H : Subgroup (model m r).Point)

def polynomials : AddSubgroup (Coeff m r) where
  carrier := {P | poly P ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hp hq
    change poly (P+Q) ∈ H
    rw [poly_add]
    exact H.mul_mem hp hq
  neg_mem' := by
    intro P hp
    change poly (-P) ∈ H
    rw [poly_neg]
    exact H.inv_mem hp

lemma stable {P Q : Coeff m r} {a : Vec (m*r)}
    (ha : point a Q ∈ H) (hp : P ∈ polynomials H) : shift P a ∈ polynomials H := by
  change poly (shift P a) ∈ H
  rw [← poly_conj a P Q]
  exact H.mul_mem (H.mul_mem (H.inv_mem ha) hp) ha

lemma stable_normal [h : H.Normal] {P : Coeff m r}
    (hp : P ∈ polynomials H) (a : Vec (m*r)) : shift P a ∈ polynomials H := by
  change poly (shift P a) ∈ H
  rw [← poly_conj a P 0]
  exact h.conj_mem' _ hp _

lemma comm_normal [h : H.Normal] {Q : Coeff m r} {a : Vec (m*r)}
    (ha : point a Q ∈ H) (P : Coeff m r) : shift P a - P ∈ polynomials H := by
  change poly (shift P a - P) ∈ H
  rw [poly_sub,← poly_conj a P Q,mul_assoc,mul_assoc,← mul_assoc (poly P)]
  exact H.mul_mem (H.inv_mem ha) (h.conj_mem _ ha _)

#print axioms poly_conj
#print axioms stable
#print axioms comm_normal
end Rigidity
end Cyclic.Orders.Nil.Lower
end
