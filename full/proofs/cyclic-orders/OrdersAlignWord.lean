import OrdersAlignEntries

/-! A written zero on the enlarged list gives exact tensor
zero when one of the pair inputs is held fixed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Align
open Finset
open NearFour (Vec Lifts StableGrid)
open NearFour.PairProof (join_lifts)
open NearFour.ShortGrid (Coeff)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d k m n : ℕ} [NeZero p]
    {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {Z : ZMod p → Vec d}
open Response (Pairs Slots)
open Menu (tensor aug)
variable (q : Pairs p)

omit [NeZero p] in
lemma aug_zero (h : q.value X = 0) : Slots q.ends q.weights (fun t => aug (X t)) = 0 := by
  have hh := (q.evaluation X).trans h
  funext i
  cases i with
  | none =>
    simp only [Slots,Menu.eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,aug,
      Pi.zero_apply,← sum_smul,q.mass,zero_smul]
  | some i =>
    simpa only [Slots,Menu.eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,aug,
      Pi.zero_apply] using congrFun hh i

omit [NeZero p] in
theorem second (h : q.value Y = 0) (v : Vec r) :
    Slots q.ends q.weights (fun t => tensor v (Y t)) = 0 := by
  funext i
  have he := congrFun (aug_zero q h) i.2
  simp only [Slots,Menu.eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,
    tensor,Pi.zero_apply] at he ⊢
  simpa only [zsmul_eq_mul,mul_sum,mul_zero,mul_left_comm] using congrArg (aug v i.1 * ·) he

omit [NeZero p] in
theorem first (h : q.value X = 0) (v : Vec s) :
    Slots q.ends q.weights (fun t => tensor (X t) v) = 0 := by
  funext i
  have he := congrFun (aug_zero q h) i.1
  simp only [Slots,Menu.eval,Finset.sum_apply,Pi.smul_apply,Function.comp_apply,
    tensor,Pi.zero_apply] at he ⊢
  simpa only [zsmul_eq_mul,sum_mul,zero_mul,mul_assoc] using congrArg (· * aug v i.2) he

omit [NeZero p] in
theorem Includes.zero (h : Includes X Y) (he : q.value X = 0) :
    q.value Y = 0 :=
  (q.evaluation Y).symm.trans (h.eval_zero _ _ ((q.evaluation X).trans he))

#print axioms first
#print axioms second
end Cyclic.Orders.Joint.Align
end
