import OrdersLowerFillBasePoint

/-! A primitive on a lattice box, with polynomial dependence on rank
and bit length. Its single function is valid simultaneously for all
bounded bases and steps. The tolerances allow exact zero cost. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Moments
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
variable {b n N D : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V] {B : Balls V}
  (hB : Short.Lift.Stable B) {R : Cochain b (n+1) V}
include hB

theorem origin (N : ℕ) (h : AllSplit B D R) (hp : AllPerm B D R) :
    ∃ f : L b → V, ∀ x : Args b (n+1), Row N x →
      B.near ((baseCost b n N * initCost (n+1) + count (n+1))*D)
        (start R x - cube f x 0) := by
  obtain ⟨hr,hz⟩ := anchored hB h hp (N+3*n)
  obtain ⟨f,hf⟩ := base_primitive hB n N _ hr hz
  refine ⟨f,fun x hx => ?_⟩
  rw [add_mul,Nat.mul_assoc,Nat.add_comm]
  exact B.join (B.symm (hp.close hB x)) (hf x hx)

theorem rebase (N : ℕ) (h : AllSplit B D R) (hp : AllPerm B D R) :
    ∃ f : L b → V, ∀ x : Args b (n+1), ∀ a : L b, Box N a → Row N x →
      B.near (totalCost n b N * D) (R (x,a) - cube f x a) := by
  obtain ⟨f,hf⟩ := origin hB (N+1) h hp
  refine ⟨f,?_⟩
  intro x a ha hx
  obtain ⟨c,y,rfl⟩ : ∃ c y, x = push c y := ⟨_,_,(push_tail x).symm⟩
  have hc : Box N c := hx 0
  have hy : Row N y := by simpa only [tail_push] using hx.tail
  have hy' := hy.up (Nat.le_succ N)
  have h₁ := hf (push (a+c) y) (box_cons (ha.add hc) hy')
  have h₂ := hf (push a y) (box_cons (ha.up (by omega)) hy')
  rw [cube_rebase]
  refine B.mono ?_ (change_near (B.minus (B.minus h₁ h₂) (h.head y a c)) ?_)
  · unfold totalCost; exact le_of_eq (by ring)
  abel

#print axioms rebase
end Primitive

theorem lattice_primitive (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {b N D : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ R : Params k (Fin b → ℤ) → V,
      (∀ i c a, B.near D (R (grow i c a) - R c - R (tail i c a))) →
      (∀ (σ : Equiv.Perm (Fin k)) c, B.near D (R (c.1 ∘ σ,c.2) - R c)) →
      ∃ f : (Fin b → ℤ) → V, ∀ c : Params k (Fin b → ℤ),
        (∀ j, (c.2 j).natAbs ≤ 2^N) → (∀ i j, (c.1 i j).natAbs ≤ 2^N) →
        B.near ((b+N+2)^C*D) (R c - alt (fun w => f (slot w c))) := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨C,hC,hb⟩ := Primitive.bound j
  refine ⟨C,hC,?_⟩
  intro b N D V _ _ B hB R h hp
  obtain ⟨f,hf⟩ := Primitive.rebase (D := D) (R := R) hB N h hp
  exact ⟨f,fun c ha hx => B.mono (Nat.mul_le_mul_right D (hb b N)) (hf c.1 c.2 ha hx)⟩

#print axioms lattice_primitive
end Cyclic.Orders.Agreement
end
