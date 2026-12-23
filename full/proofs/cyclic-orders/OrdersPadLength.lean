import OrdersPadAlphabet

/-! The signed expansion cost depends only on the maximum
length of one padding word, including for repeated letters. -/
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

lemma expand_cost (hs : ∀ w ∈ S, cost w ≤ 2^b) {w : Labels S → ℤ} (hw : cost w ≤ 2^q) :
    cost (eval (represent S) w) ≤ 2^(q+b) := by
  have he (i : I) :
      ((eval (represent S) w) i).natAbs ≤
        ∑ x, (w x).natAbs * ((represent S x) i).natAbs := by
    simp only [eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Int.natAbs_mul]
    exact Int.natAbs_sum_le _ _
  refine (sum_le_sum (s:=univ) (fun i _ => he i)).trans ?_
  rw [sum_comm,pow_add]
  simp only [← mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hw)
  rw [cost,sum_mul]
  exact sum_le_sum fun x _ => Nat.mul_le_mul_left _ (short hs x)

structure Grid (A : I → E) (S : Finset (I → ℤ)) (b q J : ℕ) : Prop where
  length : ∀ w ∈ S, cost w ≤ 2^b
  injective : Set.InjOn (eval A) (S : Set (I → ℤ))
  growth : ∀ U : Finset (I → ℤ), (∀ w ∈ U, cost w ≤ 2^q) →
    (U.image (eval A)).card ≤ S.card * 2^J

theorem Grid.nonempty (h : Grid A S b q J) : Nonempty ↥S := by
  have h₀ := h.growth {0} (by simp [cost])
  simp only [image_singleton,card_singleton] at h₀
  have hp : 0 < S.card := by
    by_contra! hs
    rw [Nat.eq_zero_of_le_zero hs,zero_mul] at h₀
    omega
  obtain ⟨w,hw⟩ := card_pos.mp hp
  exact ⟨⟨w,hw⟩⟩

#print axioms expand_cost
#print axioms Grid.nonempty
end Cyclic.Orders.Joint.Padded
end
