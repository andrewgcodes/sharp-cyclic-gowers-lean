import OrdersBatchDefs

/-! Choose the same positive multiplier on a popular
set of rows. No loss depends on the number of output coordinates
or on the requested word length. -/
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


theorem rows :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p n v d e : ℕ} [NeZero p], 2 ≤ n → e ≤ n →
      p ≤ 2^(n^2+1) → v*d ≤ 2^(48*n) →
    ∀ {I : Type} [AddCommGroup I] [Fintype I] {W : Vec d} {f : I → ZMod p → Vec v},
      Family n W e f → Nonempty (Rows (C*n) W f) := by
  obtain ⟨C,hC,h⟩ := Relay.vector
  refine ⟨C,hC,?_⟩
  intro p n v d e _ hn he hp hd I _ _ W f F
  choose q g j P hq hq' hP using fun i => (h hn he hp hd (F.row i)).2
  let key (i) : Idx (C*n) := ⟨q i-1,by have := hq i;have := hq' i;omega⟩
  have h₀ : eps 0 ≤ pr (fun _ : I => True) := by rw [Cube.pr_true];simp [eps]
  obtain ⟨c,hc⟩ := Return.pigeon _ key h₀
  rw [zero_add] at hc
  refine ⟨⟨_,hc,c.val+1,by omega,c.isLt,g,j,P,?_⟩⟩
  intro a ha x i
  have hh : q a-1 = c.val := congrArg Fin.val ha.2
  rw [show c.val+1=q a by have := hq a;omega]
  exact hP a x i

#print axioms rows
end Cyclic.Orders.Joint.Batch
end
