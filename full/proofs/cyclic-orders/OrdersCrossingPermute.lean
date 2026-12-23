import OrdersCrossingNextRows

/-! Reindexing the directions preserves the genuine derivative
at every base point. In particular the unprocessed directions
can be ordered independently of the current pivot. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


omit [Fact (Nat.Prime p)] in
lemma der_perm (σ : Equiv.Perm (Fin r)) (h : X p r) :
    der f (h ∘ σ) = der f h := by
  funext x
  unfold der Flag.corner
  refine Fintype.prod_equiv σ.finsetCongr _ _ fun w => ?_
  simp only [Equiv.finsetCongr_apply,card_map,vertex,sum_map,Function.comp_apply]
  rfl

lemma tail_avg (σ : Equiv.Perm (Fin r)) (h : X p r) (x : ZMod p) :
    avg f (Fin.cons x (h ∘ σ) : X p (r+1)) =
      avg f (Fin.cons x h : X p (r+1)) := by
  simp only [avg,insert_clock,der_perm]

def orderTail (σ : Equiv.Perm (Fin r)) (v : X p (r+1)) : X p (r+1) :=
  Fin.cons (v 0) (Fin.tail v ∘ σ)

lemma order_tail_score (σ : Equiv.Perm (Fin r)) (V : X p (r+1) → ℂ) :
    (𝔼 v, avg f v * conj (V (orderTail σ v))) = 𝔼 v, avg f v * conj (V v) := by
  let e : Equiv.Perm (X p r) :=
    ⟨fun h => h ∘ σ,fun h => h ∘ σ.symm,
      fun h => funext fun i => by simp,fun h => funext fun i => by simp⟩
  rw [expect_cons,expect_cons]
  refine expect_congr rfl fun x _ => Fintype.expect_equiv e _ _ fun h => ?_
  change avg f (Fin.cons x h : X p (r+1)) * conj (V (orderTail σ (Fin.cons x h))) =
    avg f (Fin.cons x (h ∘ σ) : X p (r+1)) * conj (V (Fin.cons x (h ∘ σ)))
  simp only [tail_avg,orderTail,Fin.cons_zero,Fin.tail_cons]

#print axioms der_perm
#print axioms tail_avg
#print axioms order_tail_score

end Cyclic.Orders.Joint.Crossing
end
