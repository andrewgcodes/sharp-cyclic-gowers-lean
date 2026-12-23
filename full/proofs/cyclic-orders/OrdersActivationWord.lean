import OrdersActivationPresent

/-! Substituting each selected column by its fixed presentation
costs exactly the common length times the signed coefficient cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Activation
open Finset
open Menu (eval cost)
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V G I J : Type} [AddCommGroup V] [AddCommGroup G]
  {k b n d m : ℕ}

namespace ListData
variable {q : X → V} (A : ListData q n m)

def expand (z : Fin A.d → ℤ) (i : Fin A.d × Fin (2^n)) := z i.1

lemma length (z : Fin A.d → ℤ) : cost (A.expand z) = 2^n * cost z := by
  rw [cost,Fintype.sum_prod_type,cost,mul_sum]
  simp only [expand,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma evaluate (P : X → G) (z : Fin A.d → ℤ) :
    eval (fill P ∘ Function.uncurry A.source) (A.expand z) = ev (A.images P) z := by
  simp only [eval,ev,Fintype.sum_prod_type,expand,images,smul_sum,Function.comp_apply,
    Function.uncurry]

lemma kernel {P : X → G} {R : AddSubgroup G} (h : respects q P R k)
    (z : Fin A.d → ℤ) (hc : 2^n * cost z ≤ 2^k) (hz : ev A.U z = 0) :
    ev (A.images P) z ∈ R := by
  rw [← evaluate]
  refine h.zero _ _ (by rwa [length]) ?_
  rwa [evaluate,columns]

variable [Fintype I]

def padded (x : I → X) (y : Fin A.d × Fin (2^n) ⊕ I) :=
  Sum.elim (Function.uncurry A.source) (some ∘ x) y

def coefficients (z : Fin A.d → ℤ) (w : I → ℤ) :=
  Sum.elim (A.expand z) (-w)

lemma cost_coefficients (z : Fin A.d → ℤ) (w : I → ℤ) :
    cost (A.coefficients z w) = 2^n*cost z + cost w := by
  rw [← length,cost,Fintype.sum_sum_type]
  simp only [coefficients,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Int.natAbs_neg,cost]

lemma mixed_eval (P : X → G) (z : Fin A.d → ℤ) (x : I → X) (w : I → ℤ) :
    eval (fill P ∘ A.padded x) (A.coefficients z w) = ev (A.images P) z - eval (P ∘ x) w := by
  rw [← evaluate,eval,Fintype.sum_sum_type]
  simp only [eval,padded,coefficients,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.neg_apply,neg_smul,sum_neg_distrib,sub_eq_add_neg]
  rfl

theorem transfer {P : X → G} {R : AddSubgroup G} (h : respects q P R k)
    (z : Fin A.d → ℤ) (x : I → X) (w : I → ℤ)
    (hc : 2^n * cost z + cost w ≤ 2^k) (hz : ev A.U z = eval (q ∘ x) w) :
    ev (A.images P) z - eval (P ∘ x) w ∈ R := by
  rw [← mixed_eval]
  refine h.zero _ _ (by rwa [cost_coefficients]) ?_
  rw [mixed_eval,columns,hz,sub_self]

#print axioms kernel
#print axioms transfer
end ListData
end Cyclic.Orders.Joint.Activation
end
