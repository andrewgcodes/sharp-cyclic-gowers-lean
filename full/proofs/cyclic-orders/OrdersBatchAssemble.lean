import OrdersBatchCheck

/-! Encode the retained mass and private labels at a
larger input scale only once. The number of coordinates does not
affect the cost of the tags. -/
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

def budget (n s : ℕ) := n+2*s

theorem assemble {C : ℕ} (hk : s+(l+1+(budget n s+e)+1)+1 ≤ k)
    (h : NearFour.Three.Family 9 k n (s*v) d C) :
    Nonempty (Bundle (pad F (Nat.le_add_right n (2*s))) R l C) := by
  obtain ⟨a,c,T,r,U,hT,hr,ht⟩ := pass R h F
  let m := budget n s
  have hm : n ≤ m := Nat.le_add_right _ _
  let G := pad F hm
  have hs : s ≤ Wide.tags m := by unfold Wide.tags m budget;omega
  have hc (x) (hx : T x) : key G a x = widen hm ∘ c := by
    funext i
    exact congrArg (widen hm) (congrFun (ht x hx).2.2.1 i)
  refine ⟨⟨a,widen hm ∘ c,T,mark G R a hs,r,divide R.q U,hr,
    (eps_le (show density n s ≤ 1+m*9 by unfold density m budget;omega)).trans hT,
    fun x hx => (ht x hx).1,hc,?_⟩⟩
  intro i x hx
  obtain ⟨_,hp,_,hU⟩ := ht x hx
  exact check G R hs hp (hc x hx) (U:=U) (fun y hy => (hU y hy).mono hm) hk i

#print axioms assemble
end Cyclic.Orders.Joint.Batch
end
