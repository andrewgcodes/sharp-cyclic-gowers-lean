import OrdersClockCodeImage

/-! The two sums used in the defect of a translated
block differ by one fixed point and a binary carry. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



def back (m : ℕ) (y : ZMod p) (b : Bool) := y + (if b then 0 else (m:ZMod p))

omit [NeZero p] in
lemma block_add (y : ZMod p) (a b : ZMod m) :
    block y a + block y b = block y (a+b) + back m y (carry a b) := by
  have ht : (a.val:ZMod p) + (b.val:ZMod p) =
      ((a+b).val:ZMod p) + (if carry a b then 0 else (m:ZMod p)) := by
    rw [← Nat.cast_add,addition a b,Nat.cast_add]
    split <;> simp
  unfold block back
  rw [add_add_add_comm y (a.val:ZMod p) y,ht]
  abel

lemma block_regular {Z : ZMod p → Vec l} (h : Regular n Z) (y : ZMod p) (m : ℕ) [NeZero m] :
    Regular (n+n+1) (fun x : ZMod m => Z (block y x)) := by
  let a (w : ZMod m × ZMod m) := (block y w.1,block y w.2)
  let b (w : ZMod m × ZMod m) := (block y (w.1+w.2),back m y (carry w.1 w.2))
  let q (w : ZMod m × ZMod m) := carry w.1 w.2
  have hq : Small 1 q := by
    apply (card_le_univ _).trans
    rw [Fintype.card_bool,pow_one]
  have hs := ((pull h a).combine (pull h b) Prod.mk).combine hq Prod.mk
  refine after hs _ ?_
  have key (x : ZMod m × ZMod m) :
      defect (fun z : ZMod m => Z (block y z)) x =
        defect Z (a x) - defect Z (b x) + Z (back m y (q x)) := by
    simp only [defect,a,b,q,block_add]
    abel
  intro x z hx
  simp only [Prod.mk.injEq,Function.comp_apply] at hx
  rw [key,key,hx.1.1,hx.1.2,hx.2]

#print axioms block_regular
end Cyclic.Orders.Joint.Digits
end
