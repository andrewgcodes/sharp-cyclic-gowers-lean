import OrdersRadixSplit
import GowersOrthogonality

/-! Use an arbitrary frequency on the support and zero
off it. The full moment counts precisely the supported
low cubes on which every high phase is trivial. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
open Cube (pr)
variable {I : Type} [AddCommGroup I] [NeZero P]


def markedPhase (D : I → Prop) (β : I → ZMod P) (t : I × ZMod P) : ℂ :=
  if D t.1 then chi (β t.1) t.2 else 0

omit [AddCommGroup I] in
lemma marked_disk (D : I → Prop) (β : I → ZMod P) : Bdd (markedPhase D β) := by
  intro t
  unfold markedPhase
  split <;> simp

def good (D : I → Prop) (β : I → ZMod P) (a : Params k I) :=
  inside D a ∧ ∀ z, highPhase (fun w => β (slot w a)) z = 1

theorem marked_mean (D : I → Prop) (β : I → ZMod P) (a : Params k I) :
    (𝔼 z : Params k (ZMod P), ∏ w : Word k,
      twist w.card (markedPhase D β (slot w a,slot w z))) =
    if good D β a then (1:ℂ) else 0 := by
  by_cases h : inside D a
  · have hi : ∀ w, D (slot w a) := h
    simp only [good,h,true_and,markedPhase,hi,if_true]
    exact highPhase_mean (fun w => β (slot w a))
  have he (z : Params k (ZMod P)) :
      (∏ w : Word k, twist w.card (markedPhase D β (slot w a,slot w z))) = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ w, D (slot w a) from h)
    apply prod_eq_zero (mem_univ i)
    simp [markedPhase,hi]
  simp [he,good,h]

theorem marked_moment [Fintype I] (hk : 0 < k) (D : I → Prop) (β : I → ZMod P) :
    U k (markedPhase D β) ^ (2^k) = pr (good (k:=k) D β) := by
  apply Complex.ofReal_inj.mp
  rw [Gowers.U_pow hk,mixed_split,Gowers.pr_expect,Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [marked_mean]
  split <;> simp

#print axioms marked_disk
#print axioms marked_mean
#print axioms marked_moment

end Cyclic.Orders.Joint.Radix
end
