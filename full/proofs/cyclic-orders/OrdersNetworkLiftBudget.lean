import OrdersNetworkLiftProject

/-! Use a single polynomial bit limit and pad all lift lists with zero
columns. The tag count still has a linear exponent. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}
namespace LinearLift
variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

lemma pad (hd : d ≤ m) (A : Fin d → V) (z : H → Fin d → ℚ)
    (hA : ∀ i, Uses m D (A i)) (hb : ∀ x i, |z x i| ≤ (2:ℚ)^m)
    (hi : ∀ x y i, ∃ k : ℤ, defect z x y i = (k:ℚ)) :
    ∃ (P : Fin m → V) (w : H → Fin m → ℚ), (∀ i, Uses m D (P i)) ∧
      (∀ x i, |w x i| ≤ (2:ℚ)^m) ∧ (∀ x y i, ∃ k : ℤ, defect w x y i = (k:ℚ)) ∧
      ∀ x, Fintype.linearCombination ℚ P (w x) = Fintype.linearCombination ℚ A (z x) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨Fin.append A (0 : Fin l → V),fun x => Fin.append (z x) (0 : Fin l → ℚ),
    ?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hA i
    | right i => rw [Fin.append_right]; exact Uses.zero _ _
  · intro x i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hb x i
    | right i => simp only [Fin.append_right,Pi.zero_apply,abs_zero];positivity
  · intro x y i
    cases i using Fin.addCases with
    | left i => simp only [defect,Pi.sub_apply,Pi.add_apply,Fin.append_left]; exact hi x y i
    | right i => exact ⟨0, by simp [defect]⟩
  · intro x
    simp [Fintype.linearCombination_apply,Fin.sum_univ_add]

set_option exponentiation.threshold 700000 in
lemma tag_bound (hn : 2 ≤ n) : tagBits n ≤ colBits n := by
  have hh : 220 ≤ n^8 := (by decide : 220 ≤ 2^8).trans (Nat.pow_le_pow_left hn _)
  have ht := Nat.one_le_pow 50 n (show 0 < n by omega)
  calc tagBits n ≤ 220*n^50 := by unfold tagBits;omega
       _ ≤ n^8*n^50 := Nat.mul_le_mul_right _ hh
       _ ≤ colBits n := by
         rw [← pow_add,colBits]
         have k : 8+50 ≤ 700000 := by decide
         exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn) k

lemma cost_bound (hm : 32 ≤ m) (ht : t ≤ m) :
    32*m+m*t + m*(4*(32*m+m*t))+(t+t+t) ≤ m^6 := by
  have h₁ : 32*m+m*t ≤ 2*m^2 := by
    rw [sq,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ ht)
  have h₂ := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 4 h₁)
  have hp : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have hq : m^2 ≤ m^3 := Nat.pow_le_pow_right (by omega) (by decide)
  calc _ ≤ 13*m^3 := by linarith only [hp,hq,ht,h₁,h₂]
       _ ≤ m*m^3 := Nat.mul_le_mul_right _ (by omega)
       _ ≤ m^6 := by rw [← pow_succ'];exact Nat.pow_le_pow_right (by omega) (by decide)

lemma budget (hn : 2 ≤ n) :
    2 ≤ colBits n ∧ colBits n ≤ (colBits n)^6 ∧
    tagBits n + (colBits n)^5 ≤ (colBits n)^6 ∧ cost n ≤ (colBits n)^6 := by
  have hm : 32 ≤ colBits n := by have := tag_bound hn;unfold tagBits at this;omega
  refine ⟨by omega,Nat.le_self_pow (by decide) _,?_,cost_bound hm (tag_bound hn)⟩
  have h := (tag_bound hn).trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  rw [pow_succ (colBits n) 5]
  exact (Nat.add_le_add_right h _).trans ((Nat.mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ (by omega)))

#print axioms pad
#print axioms budget
end LinearLift
end Cyclic.Orders.Agreement
end
