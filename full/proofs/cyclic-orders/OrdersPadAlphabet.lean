import OrdersSlideRechart

/-! Treat each padding word as a single label. Add a zero
anchor. Every new relation expands into an old signed word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Padded
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E]
  {S : Finset (I → ℤ)} {m q J k n s b : ℕ} {A : I → E} {F : I → ℝ}

abbrev Labels (S : Finset (I → ℤ)) := Option (I ⊕ ↥S)

def represent (S : Finset (I → ℤ)) : Labels S → I → ℤ
  | none => 0
  | some (.inl i) => Test.atom i
  | some (.inr w) => w.val

def enlarge (S : Finset (I → ℤ)) (A : I → E) (x : Labels S) := eval A (represent S x)

@[simp] lemma empty (S : Finset (I → ℤ)) (A : I → E) : enlarge S A none = 0 := by
  simp [enlarge,represent,eval]

@[simp] lemma live (S : Finset (I → ℤ)) (A : I → E) (i : I) :
    enlarge S A (some (.inl i)) = A i := Test.atom_eval A i

def pad (S : Finset (I → ℤ)) (w : ↥S) : Labels S := some (.inr w)

lemma short (hs : ∀ w ∈ S, cost w ≤ 2^b) :
    ∀ i, cost (represent S i) ≤ 2^b := by
  rintro (_ | (i|w))
  · simp [represent,cost]
  · rw [represent,Test.atom_cost]
    exact Nat.one_le_pow _ _ (by decide)
  exact hs w.val w.property

lemma expand (S : Finset (I → ℤ)) (A : I → E) (w : Labels S → ℤ) :
    eval (enlarge S A) w = eval A (eval (represent S) w) := by
  simp only [eval,enlarge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,smul_sum,sum_smul,mul_smul]
  rw [sum_comm]

#print axioms expand
end Cyclic.Orders.Joint.Padded
end
