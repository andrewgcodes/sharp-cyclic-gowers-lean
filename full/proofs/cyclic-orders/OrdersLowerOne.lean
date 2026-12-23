import OrdersDescentNPBasic
import OrdersCoordNear

/-! A one-edge zero difference is a collision of the two endpoint
labels. The endpoints are independent, so some label class inside A
has at least the original ambient edge density. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

theorem one_edge_class {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    (A : H → Prop) (q : H → V) :
    ∃ v : V, pr (exactCube (d := 1) A q) ≤ pr (fun x => A x ∧ q x = v) := by
  let P (x y : H) := A x ∧ q x = q y
  have hu := Near.pair_uniform (H := H) (∅ : Word 1) {0} (by simp)
  have hd : pr (exactCube (d := 1) A q) ≤ pr (fun z : H × H => P z.1 z.2) := by
    rw [← Chord.pullback hu (fun z : H × H => P z.1 z.2)]
    apply pr_mono
    intro c hc
    refine ⟨hc.1 ∅,?_⟩
    have he := hc.2
    have hv : (univ : Finset (Word 1)) = {∅,{0}} := by decide
    rw [alt,hv,sum_insert (by simp),sum_singleton] at he
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using he)
  rw [pr_pair_rev P] at hd
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => pr (fun x => P x y)) univ_nonempty
  exact ⟨q y,hd.trans (Law.avg_of_le _ fun x _ => hy x (mem_univ x))⟩

theorem sparse_real_one (a b : ℕ) : SparseReal 1 a b := by
  refine ⟨1,le_rfl,fun n _ => ⟨0,?_⟩⟩
  intro p _ _ A q h
  obtain ⟨v,hv⟩ := one_edge_class A q
  rw [one_mul]
  exact ⟨fun x => A x ∧ q x = v,fun _ => v,fun _ hx => hx.1,h.trans hv,
    NP.const _ _ _ _,fun _ hx => hx.2⟩

#print axioms one_edge_class
#print axioms sparse_real_one
end Cyclic.Orders.Agreement
end
