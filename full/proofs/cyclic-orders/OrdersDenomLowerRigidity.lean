import OrdersDenomLowerHorizontal

/-! Normal subgroup rigidity. A nonzero vertical coefficient can be
detected by iterating one-block differences. A nonzero translation
gives a nonzero vertical element by testing a linear monomial. These
facts already yield a nontrivial intersection with the centre before
any closure under real powers is imposed. -/

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r : ℕ}

namespace Rigidity

lemma split_label (α : Label m r) (hn : α ≠ botLabel m r) :
    ∃ (i : Fin m) (j : Fin r) (β : Label m r),
      β i = none ∧ Function.update β i (some j) = α := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change α i ≠ none at hi
  obtain ⟨j,hj⟩ : ∃ j, α i = some j := by
    cases h : α i with
    | none => contradiction
    | some j => exact ⟨j,rfl⟩
  exact ⟨i,j,Function.update α i none,Function.update_self ..,
    by rw [Function.update_idem,← hj,Function.update_eq_self]⟩

lemma coord_form (i : Fin m) (j : Fin r) (a : Vec (m*r)) :
    eval (Pi.single (Function.update (botLabel m r) i (some j)) 1) a = a (idx i j) := by
  let β := botLabel m r
  have he : entry a β (Function.update β i (some j)) = a (idx i j) := by
    rw [entry,prod_eq_single i]
    · rw [Function.update_self]
      rfl
    · intro u _ hu
      rw [Function.update_of_ne hu,factor_same]
    · simp
  simpa [eval,shift,Pi.single_apply,ite_mul,β] using he

variable (H : Subgroup (model m r).Point) [H.Normal]

lemma vertical_zero
    (h : ∀ c : ℝ, (model m r).ofVec (center m r c) ∈ H → c = 0)
    (P : Coeff m r) (hp : P ∈ polynomials H) : P = 0 := by
  suffices ∀ k : ℕ, ∀ Q ∈ polynomials H,
      (∀ α : Label m r, k ≤ (support α).card → Q α = 0) → Q = 0 from
    this (m+1) P hp fun α ha => False.elim ((support_le α).not_gt ha)
  intro k
  induction k with
  | zero => exact fun Q _ hQ => funext fun α => hQ α (Nat.zero_le _)
  | succ k ih =>
    intro Q hq ht
    have hz (i : Fin m) (j : Fin r) : shift Q (axis (idx i j) 1) - Q = 0 := by
      refine ih _ ((polynomials H).sub_mem (stable_normal H hq _) hq) ?_
      intro α hα
      rw [shift_axis_coeff]
      split
      next he => rw [ht _ (by rw [support_update_card i j he];omega),zero_mul]
      next => rfl
    have hb : Q = Pi.single (botLabel m r) (Q (botLabel m r)) := by
      funext α
      by_cases ha : α = botLabel m r
      · rw [ha,Pi.single_eq_same]
      rw [Pi.single_eq_of_ne ha]
      obtain ⟨i,j,β,hβ,hα⟩ := split_label α ha
      have he := congrFun (hz i j) β
      rwa [shift_axis_coeff,if_pos hβ,hα,mul_one,Pi.zero_apply] at he
    have hc : Q (botLabel m r) = 0 := by
      apply h
      change poly (Pi.single (botLabel m r) (Q (botLabel m r))) ∈ H
      rw [← hb]
      exact hq
    rw [hb,hc,Pi.single_zero]

theorem normal_meets (hne : H ≠ ⊥) :
    ∃ c : ℝ, c ≠ 0 ∧ (model m r).ofVec (center m r c) ∈ H := by
  by_contra! hs
  have hz (c) (hc : (model m r).ofVec (center m r c) ∈ H) : c = 0 :=
    by_contra fun h => hs c h hc
  apply hne
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨a,P,rfl⟩ := point_surjective x
  have ha : a = 0 := by
    funext u
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective u
    let Q : Coeff m r := Pi.single (Function.update (botLabel m r) i (some j)) 1
    have he : shift Q a - Q = 0 := vertical_zero H hz _ (comm_normal H hx Q)
    have he' : eval Q a = eval Q 0 := by
      rw [eval_zero,eval,sub_eq_zero.mp he]
    rw [show eval Q a = _ from coord_form i j a,show eval Q 0 = _ from coord_form i j 0] at he'
    exact he'
  subst a
  have hp : P ∈ polynomials H := hx
  rw [vertical_zero H hz P hp]
  exact Subgroup.mem_bot.mpr poly_zero

lemma center_power (m r : ℕ) (w t : ℝ) :
    (model m r).exp (t • (model m r).log (center m r w)) = center m r (t*w) := by
  rw [center_axis,center_axis,Model.log_axis]
  have he (i : Fin (dim m r)) : t • axis i w = axis i (t*w) := by
    funext j
    simp [axis,mul_ite]
  rw [he,Model.exp_axis]

#print axioms normal_meets
end Rigidity

theorem normal_center (_hm : 1 ≤ m) (_hr : 1 ≤ r) (H : Subgroup (model m r).Point)
    [H.Normal] (hne : H ≠ ⊥)
    (hpow : ∀ x : Vec (dim m r), (model m r).ofVec x ∈ H →
      ∀ t : ℝ, (model m r).ofVec ((model m r).exp (t • (model m r).log x)) ∈ H)
    (c : ℝ) : (model m r).ofVec (center m r c) ∈ H := by
  obtain ⟨w,hw,h⟩ := Rigidity.normal_meets H hne
  have he := hpow _ h (c/w)
  rwa [Rigidity.center_power,div_mul_cancel₀ _ hw] at he

#print axioms normal_center
#print axioms horizontal_top
end Cyclic.Orders.Nil.Lower
end
