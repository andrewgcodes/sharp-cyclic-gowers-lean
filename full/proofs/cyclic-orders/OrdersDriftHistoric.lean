import OrdersDriftUnique
import OrdersOrientedAll

/-! A recurrent letter has a dense set of labels. Every field
increment is presented by a short zero-mass word on those labels.
Comparison of two or three presentations uses only the indicated
word budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
open Menu (Supported cost eval Walk step_cost step_domain eval_step cost_sub eval_diff)
variable {p k : ℕ} [Fact (Nat.Prime p)] {S : ZMod p → Prop}

def Flat (U : Vec r) (n k : ℕ) (S : ZMod p → Prop) (g : ZMod p → ℝ) :=
  ∀ w : ZMod p → ℤ, Menu.Supported S w → cost w ≤ 2^k → (∑ a, w a = 0) →
    eval id w = 0 → IBox n U (eval g w)

lemma cost_neg (w : ZMod p → ℤ) : cost (-w) = cost w := by
  simp only [cost,Pi.neg_apply,Int.natAbs_neg]

lemma cost_add (u v : ZMod p → ℤ) : cost (u+v) ≤ cost u + cost v := by
  simpa only [cost_neg,sub_neg_eq_add] using cost_sub u (-v)

lemma eval_add {V : Type} [AddCommGroup V] (f : ZMod p → V) (u v : ZMod p → ℤ) :
    eval f (u+v) = eval f u + eval f v := by
  simp only [eval,Pi.add_apply,add_smul,sum_add_distrib]

omit [Fact (Nat.Prime p)] in
lemma supported_add {u v : ZMod p → ℤ} (hu : Menu.Supported S u) (hv : Menu.Supported S v) :
    Menu.Supported S (u+v) := by
  intro i hi
  by_cases h : u i = 0
  · exact hv i (by simpa [h] using hi)
  exact hu i h

variable {g : ZMod p → ℝ}

theorem presented (h : Flat U n (k+4) S g)
    (w : ∀ t : ZMod p, Walk S (k+2) t) :
    let F := fun t => eval g (w t).coeff
    (∀ x y, IBox n U (F x + F y - F (x+y))) ∧
    ∀ x y, S x → S y → IBox n U (g x-g y-F (x-y)) := by
  dsimp only
  constructor
  · intro x y
    rw [← eval_add,← eval_diff]
    apply h
    · exact (supported_add (w x).domain (w y).domain).sub (w _).domain
    · apply (cost_sub _ _).trans
      apply (Nat.add_le_add ((cost_add _ _).trans (Nat.add_le_add
        (w x).bound (w y).bound)) (w _).bound).trans
      rw [show k+4=k+2+2 by omega,pow_add (2:ℕ) (k+2) 2]
      omega
    · simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,Walk.zero,
        add_zero,sub_zero]
    rw [eval_diff,eval_add,Walk.displacement,Walk.displacement,Walk.displacement,sub_self]
  intro x y hx hy
  rw [← eval_step,← eval_diff]
  apply h
  · exact (step_domain hx hy).sub (w _).domain
  · apply (cost_sub _ _).trans
    apply (Nat.add_le_add (step_cost x y) (w _).bound).trans
    rw [show k+4=k+2+2 by omega,pow_add (2:ℕ) (k+2) 2]
    have : 1 ≤ (2:ℕ)^(k+2) := Nat.one_le_two_pow
    omega
  · simp only [Pi.sub_apply,sum_sub_distrib,Menu.step_zero,Walk.zero,sub_zero]
  rw [eval_diff,eval_step,id_eq,id_eq,Walk.displacement,sub_self]

#print axioms presented
end Cyclic.Orders.Joint.Drift
end
