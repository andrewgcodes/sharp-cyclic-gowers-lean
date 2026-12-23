import OrdersBatchBundle

/-! The same sampled intersection is sufficient for
every word, label and output component in the retained set. -/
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

theorem check {a : Fin 9 → I} {c : Fin 9 → Idx n} {x : I}
    (hs : s ≤ Wide.tags n)
    (hp : ∀ i, R.S (Stack.others a x i))
    (hc : key F a x = c)
    (hU : Pass k n R.P W U (Stack.others a x))
    (hk : s+(l+1+(n+e)+1)+1 ≤ k)
    (i : Fin v) :
    Stack.Holds n l W (divide R.q U) (project f i) a
      (fun j => (family F i).P (c j)) x (mark F R a hs x) := by
  intro w hv hw ht
  apply quotient R.pos
  apply hU
  intro j
  let y := Stack.others a x j
  have he : x+y = a j := by change x + (a j - x) = _;abel
  have hi : F.id x y = c j := congrFun hc j
  have hl : w.Valid (F.label x y) := hv.mono fun u v h => congrArg Prod.fst (congrFun h j)
  have hg : w.Valid (R.tag y) :=
    hv.mono fun u v h => widen_inj hs (congrArg Prod.snd (congrFun h j))
  have ha : IBox l W (w.eval (project f i (x+y))) := by rw [he];exact (ht j).1
  have hb : IBox l W (w.eval ((family F i).P (F.id x y))) := by rw [hi];exact (ht j).2
  obtain ⟨u,v,hu,hv',h⟩ := accept F R x y (hp j) i w hw hl hg ha hb hk
  exact ⟨u,v,hu,hv',h.symm⟩

#print axioms check
end Cyclic.Orders.Joint.Batch
end
