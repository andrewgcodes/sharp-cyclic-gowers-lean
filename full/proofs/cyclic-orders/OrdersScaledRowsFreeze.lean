import OrdersScaledRowsFit

/-! Restrict to rows with popular agreement fibres and
a single private denominator. Translating the partners inside
this subfamily keeps the same denominator on each of them. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}


variable [NeZero p] {E : Table π n m F}

def rows (Q : Pair p → Prop) (s : ℕ) (x : ZMod p) := eps s ≤ pr (fun y => Q (x,y))

theorem Charts.freeze (R : Charts π cover E j k)
    {Q : Pair p → Prop} (hs : 1 ≤ s) (hQ : eps s ≤ pr Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^j ∧ eps (2*s+j) ≤
      pr (fun x => rows Q (2*s) x ∧ (R.live x).q = q) := by
  have hh : eps (2*s) ≤ pr (rows Q (2*s)) := Return.many (fun x y => Q (x,y)) hs hQ
  let tag (x : ZMod p) : Idx j := ⟨(R.live x).q-1,by
    have h := (R.live x).lo
    have h' := (R.live x).hi
    omega⟩
  obtain ⟨i,hi⟩ := Return.pigeon _ tag hh
  refine ⟨i.val+1,by omega,i.isLt,hi.trans (pr_mono ?_)⟩
  intro x hx
  have he : (R.live x).q-1 = i.val := congrArg Fin.val hx.2
  have ht := (R.live x).lo
  exact ⟨hx.1,by omega⟩

theorem keep_rows {Q : Pair p → Prop} {S : ZMod p → Prop}
    (hv : ∀ x, S x → rows Q s x) (hh : eps l ≤ pr S) :
    eps (l+s) ≤ pr (fun z => S z.1 ∧ Q z) := by
  apply Return.join S (fun x y => S x ∧ Q (x,y)) hh
  intro x hx
  exact (hv x hx).trans (pr_mono fun _ h => ⟨hx,h⟩)

#print axioms Charts.freeze
#print axioms keep_rows

end Cyclic.Orders.Joint.ScaledPair
end
