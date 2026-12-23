import OrdersBatchFirstFreeze

/-! Use conditional sampling on the restricted indices.
The selected error list does not depend on the row or word that
will later be tested. -/
noncomputable section
namespace Cyclic.Orders.Joint.Batch
open Finset
open Cube (pr pr_mono)
open Sharp (eps)
open Denom.Exact (IBox)
open NearFour (Vec Formal)
open NearFour.Three (box_neg box_add box_sub)
open Walks (Palette)
open Stencil (boxes)
open Menu (eval cost)
open Ordered (Idx)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n v p A d e r k l j b s m : ℕ} [NeZero p]
  {I H : Type} [AddCommGroup I] [Fintype I] [AddCommGroup H] [Fintype H]
  {W : Vec d} {U : Vec r} {f : I → H → Vec v}


variable (F : Family n W e f) (R : Rows s W f)

open NearFour.Three (Pass)

omit [Fintype H] in
theorem pass {C : ℕ} (h : NearFour.Three.Family 9 k n (s*v) d C)
    (F : Family A W e f) :
    ∃ (a : Fin 9 → I) (c : Fin 9 → Idx A) (T : I → Prop) (r : ℕ) (U : Vec r),
      eps (density A s) ≤ pr T ∧ r ≤ C ∧ ∀ x, T x → R.S x ∧
      (∀ j, R.S (Stack.others a x j)) ∧ key F a x = c ∧
      Pass k n R.P W U (Stack.others a x) := by
  obtain ⟨r,U,hr,hU⟩ := NearFour.Three.capacities (by decide) h R.S R.P W
  have h₀ : eps (1+s*9) ≤ eps 1 * pr R.S ^ 9 := by
    rw [Drop.eadd,Drop.emul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eps_pos _).le R.mass _)
      (eps_pos _).le
  obtain ⟨a,c,T,hT,ht⟩ := freeze F R.S R.mass _ (h₀.trans hU)
  refine ⟨a,c,T,r,U,hT,hr,?_⟩
  intro x hx
  obtain ⟨hs,⟨h₁,h₂⟩,h₃⟩ := ht x hx
  exact ⟨hs,h₁,h₃,h₂⟩

#print axioms pass
end Cyclic.Orders.Joint.Batch
end
