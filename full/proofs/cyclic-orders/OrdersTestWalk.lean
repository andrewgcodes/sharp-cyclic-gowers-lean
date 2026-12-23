import OrdersTestParseval

/-! Begin a sum with a single padding letter. The subsequent
n positions are sampled independently with replacement. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]

abbrev Walk (W X : Type) (n : ℕ) := W × (Fin n → X)

def position (B : W → Z m) (A : X → Z m) (z : Walk W X n) :=
  B z.1 + ∑ i, A (z.2 i)

def weight (g : W → ℂ) (f : X → ℂ) (z : Walk W X n) :=
  g z.1 * ∏ i, f (z.2 i)

lemma phase_sum [NeZero M] (v : Grid M m) (f : Fin n → Z m) :
    phase (∑ i, f i) v = ∏ i, phase (f i) v := by
  classical
  suffices h : ∀ s : Finset (Fin n), phase (∑ i ∈ s, f i) v = ∏ i ∈ s, phase (f i) v from
    h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,Sharp.phase_add_left,ih]

theorem product [NeZero M] (n : ℕ) (B : W → Z m) (A : X → Z m)
    (g : W → ℂ) (f : X → ℂ) (v : Grid M m) :
    wave (position (n:=n) B A) (weight g f) v = wave B g v * wave A f v ^ n := by
  have he (z : Walk W X n) :
      weight g f z * phase (position B A z) v =
        (g z.1 * phase (B z.1) v) * ∏ i, (f (z.2 i) * phase (A (z.2 i)) v) := by
    rw [weight,position,Sharp.phase_add_left,phase_sum,prod_mul_distrib]
    ring
  have hh : (∑ x : Fin n → X, ∏ i, (f (x i) * phase (A (x i)) v)) = wave A f v ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => f x * phase (A x) v)]
    rw [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [wave]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,hh]
  rw [← sum_mul]
  rfl

theorem pad (B : W → Z m) (g : W → ℂ) (hb : Function.Injective B) (hg : ∀ w, ‖g w‖ = 1) :
    (Pin.collision B g).re = Fintype.card W := by
  simp only [Pin.collision,hb.eq_iff,sum_ite_eq,mem_univ,if_true,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,hg]
  simp

#print axioms product
#print axioms pad
end Cyclic.Orders.Joint.Test
end
