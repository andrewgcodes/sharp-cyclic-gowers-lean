import OrdersPeel

/-! The zero-order predicate is a test at the base vertex. Keeping it
as the initial case allows all positive orders to use the same step. -/
noncomputable section
namespace Cyclic.Orders
open Cube Finset Sharp
open scoped Classical
set_option autoImplicit false

theorem sparse_zero : Sparse 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n hn H V _ _ _ _ A q he
  refine ⟨fun x => A x ∧ q x = 0,fun _ h => h.1,?_,⊥,inferInstance,by simp,fun x hx => ?_⟩
  · rw [one_mul]
    let P := fun x : H => A x ∧ q x = 0
    have h₀ (x : Params 0 H) (h : exactCube A q x) : P x.2 := by
      have ha := h.1 ∅
      have hq := h.2
      rw [alt,Fintype.sum_unique,show (default : Word 0) = ∅ from Subsingleton.elim _ _] at hq
      simpa [P,slot,Gowers.vertex] using And.intro ha hq
    have h := he.trans (pr_mono h₀)
    rw [pr_pair (fun _ : Fin 0 → H => P),Law.avg_const] at h
    exact h
  · simpa using hx.2

#print axioms sparse_zero
end Cyclic.Orders
end
