import OrdersNetworkDual
import OrdersPartnersPotential
import OrdersCoord

/-! The same cost controls divergence from uniform and the contraction
of a relative law. We use ordered pairs with both signs, so a triple's
coefficient is 19/(30 (N-2)). The diagonal terms cancel identically. -/

noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}
open Root (Index sign)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {μ ν : Law (Params d H)}

def coeff (I : Type) [Fintype I] : ℝ :=
  slots I - price I * size I ^ 3 - 1 / 40

def cost (μ ν : Law (Params d H)) : ℝ :=
  Variation.cost (edgeMap (d := d)) (faceMap (d := d)) (coeff (Index d)) (price (Index d)) μ ν

lemma pair_sum (μ ν : Law (Params d H)) :
    pairs (edge μ ν) = slots (Index d) * μ.KL ν - ∑ i : Edge d, divAt μ ν (edgeMap i) := by
  simp only [Edge,Fintype.sum_prod_type,Fintype.sum_bool,pairs,edge,loss,
    sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,slots,size]
  ring

lemma face_sum (μ ν : Law (Params d H)) :
    triples (face μ ν) = size (Index d)^3 * μ.KL ν -
      ∑ j : Face d, divAt μ ν (faceMap j) := by
  simp only [Face,Fintype.sum_prod_type,triples,face,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,size]
  ring

lemma cost_eq (μ ν : Law (Params d H)) : cost μ ν =
    pairs (edge μ ν) - price (Index d) * triples (face μ ν) - μ.KL ν / 40 := by
  rw [pair_sum,face_sum,cost,Variation.cost,coeff]
  ring

lemma global (hd : 10 ≤ d+1) (ν : Law (Params d H)) :
    ν.KL (Law.unif _) ≤ pairs (edge ν (Law.unif _)) := by
  refine (Root.global_bound ν (by omega)).trans_eq ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_erase univ (f := edge ν (Law.unif _) a) (edge_diag (sublaw_unif ν) a)]
  refine sum_congr rfl fun b hb => ?_
  have hab := Ne.symm (mem_erase.mp hb).1
  simp only [Fintype.sum_bool,edge,loss,edgeMap,if_neg hab,Root.e]

lemma local_bound (ν : Law (Params d H)) :
    2 * triples (face ν (Law.unif _)) ≤ 3 * ((size (Index d) - 2) *
      pairs (edge ν (Law.unif _))) := by
  apply aggregate _ _ (edge_diag (sublaw_unif ν)) (face_diag (sublaw_unif ν))
  intro a b c hab hac hbc
  have h := Root.triple_bound ν a b c hab hac hbc
  have hr : ¬ (a = b ∨ a = c ∨ b = c) := by tauto
  simp only [edge,loss,face,faceMap,edgeMap,if_neg hab,if_neg hac,if_neg hbc,if_neg hr]
  simp only [Root.e] at h
  linarith only [h]

lemma cost_lower (hd : 10 ≤ d+1) (ν : Law (Params d H)) :
    ν.KL (Law.unif _) / 40 ≤ cost ν (Law.unif _) := by
  have hL := mul_le_mul_of_nonneg_left (local_bound ν) (price_pos (index_size hd)).le
  have he := congrArg (fun t => t * pairs (edge ν (Law.unif _))) (price_eq (index_size hd))
  rw [cost_eq]
  linarith only [global hd ν,hL,he]

lemma cost_upper (hd : 10 ≤ d+1) (h : sublaw μ ν) :
    cost μ ν ≤ slots (Index d) * μ.KL ν := by
  have h₁ : 0 ≤ ∑ i : Edge d, divAt μ ν (edgeMap i) :=
    sum_nonneg fun _ _ => divAt_nonneg h _
  have h₂ : 0 ≤ triples (face μ ν) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => face_nn h _ _ _
  rw [cost_eq,pair_sum]
  linarith only [h₁,mul_nonneg (price_pos (index_size hd)).le h₂,μ.KL_nonneg ν h]

#print axioms cost_eq
#print axioms cost_lower
#print axioms cost_upper
end Charge
end Cyclic.Orders
end
