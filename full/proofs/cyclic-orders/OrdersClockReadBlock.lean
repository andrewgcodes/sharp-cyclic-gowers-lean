import OrdersClockReadClose

/-! Freeze one translate of the whole small cyclic
block and the value of the large-cycle carry. The map into the
small cycle on the accepted points is a translation. -/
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



def block (y : ZMod p) (x : ZMod m) := y + (x.val : ZMod p)

lemma shift (y : ZMod p) (c : Bool) (hm : m ≤ p) (x : ZMod m)
    (hx : carry y (x.val : ZMod p) = c) :
    restrict m (block y x) = x + ((y.val : ZMod m)-(if c then 0 else (p:ZMod m))) := by
  have h := addition y (x.val:ZMod p)
  rw [hx,ZMod.val_natCast_of_lt (x.val_lt.trans_le hm)] at h
  have hh := congrArg (fun j : ℕ => (j:ZMod m)) h
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,ZMod.natCast_zmod_val] at hh
  unfold restrict block
  rw [← add_sub_assoc,add_comm x,hh,add_sub_cancel_right]

lemma choose_block (m : ℕ) [NeZero m] (hp : m ≤ p) {T : ZMod p → Prop} (hT : eps n ≤ pr T) :
    ∃ (y : ZMod p) (a : ZMod m) (S : ZMod m → Prop), eps (n+1) ≤ pr S ∧
      ∀ x, S x → T (block y x) ∧ restrict m (block y x) = x+a := by
  have h : eps n ≤ pr (fun z : ZMod m × ZMod p => T (block z.2 z.1)) :=
    Cube.pr_fubini (fun x y => T (block y x))
      (fun x => hT.trans_eq (Cube.pr_shift T (x.val:ZMod p)).symm)
  obtain ⟨y,hy⟩ := Return.freeze (fun x y => T (block y x)) h
  obtain ⟨c,hc⟩ := Drop.freeze _ (fun x : ZMod m => carry y (x.val : ZMod p))
    (show Fintype.card Bool ≤ 2^1 by decide) hy
  exact ⟨y,_,_,hc,fun x hx => ⟨hx.1,shift y c hp x hx.2⟩⟩

#print axioms choose_block
end Cyclic.Orders.Joint.Digits
end
