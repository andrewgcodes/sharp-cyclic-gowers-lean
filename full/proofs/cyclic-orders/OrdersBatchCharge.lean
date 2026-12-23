import OrdersBatchRows

/-! A shifted row supplies a certificate for every
coordinate of the live word. The new multiplier enlarges only
the coefficient lengths in the common error box. -/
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

theorem accept (a b : I) (hb : R.S b) (i : Fin v) (w : Formal H)
    (hl : w.length ≤ 2^l) (h₀ : w.Valid (F.label a b)) (h₁ : w.Valid (R.tag b))
    (h₂ : IBox l W (w.eval (project f i (a+b))))
    (h₃ : IBox l W (w.eval ((family F i).P (F.id a b))))
    (hk : s+(l+1+(n+e)+1)+1 ≤ k) :
    Wide.Pair (R.P b) W k k (R.q • w.eval (project f i a)) := by
  have hh := Stack.charge (family F i) a b w hl h₀
  have hu := box_add hh ((box_add h₂ h₃).mono (Nat.le_add_right _ (n+e)))
  rw [show (family F i).id a b = F.id a b from rfl,show ∀ x y z : ℝ, x-y-z+(y+z)=x by intros;abel] at hu
  obtain ⟨x,y,hx,hy,he⟩ := private_word R hb h₁ hl i
  have hneg : Wide.Pair (R.P b) W (l+1+s) (l+1+s) (-(R.q • w.eval (project f i b))) :=
    ⟨-x,-y,box_neg hx,box_neg hy,by rw [← neg_add,he]⟩
  have hv := Digits.rescale hu R.bound (le_refl _)
  have hc := Wide.allowance hneg hv (show l+1+s ≤ k by omega) (by omega) hk
  rw [smul_add,show ∀ x y : ℝ, -y+(x+y)=x by intros;abel] at hc
  exact hc

#print axioms accept
end Cyclic.Orders.Joint.Batch
end
