import OrdersRemoveFifth

/-! Use one reference for each occupied tag. There is
no charge for the number of classes or for their sizes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


variable {H J K : Type} [Fintype H] [Nonempty H] [Fintype J] [Nonempty J]

theorem reference (tag : H → K) (D : H → J → Prop)
    (hp : eps v ≤ pr (fun z : H × J => D z.1 z.2)) :
    ∃ f : K → H, (∀ x, tag (f (tag x)) = tag x) ∧
      eps (v*2) ≤ pr (fun z : H × J => D z.1 z.2 ∧ D (f (tag z.1)) z.2) := by
  have hh (x y : H) (_ : tag x = tag y) :
      pr (fun i => (D x i ∧ D y i) ∧ ¬ True) ≤ 0 := by
    rw [Cube.pr_num,Counting.num_sum]
    simp
  obtain ⟨f,hf,ht⟩ := Cells.reference tag (P:=D) (Q:=fun _ _ _ => True)
    hh (eps_pos _).le hp
  rw [sub_zero,← eps_pow] at ht
  exact ⟨f,hf,ht.trans (Cube.pr_mono fun _ h => ⟨h.1,h.2.1⟩)⟩

#print axioms reference
end Refine
end Cyclic.Orders.Joint.Response
end
