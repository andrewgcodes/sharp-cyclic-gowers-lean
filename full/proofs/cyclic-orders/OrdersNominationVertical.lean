import OrdersNominationAggregate

/-! The common field relation certifies the private plane error
of an aggregate, with its original supports and arbitrary signs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox)
namespace Plane
variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℝ V]
  {p r s d n k l : ℕ} [NeZero p] {A : ZMod p × ZMod p → Prop}
  {q : ZMod p → ZMod p → V} (M : Plane p r s d n A q)

theorem tensor_zero (w : J → ℤ) (u : J → I → ℤ) (b b' : J → ZMod p) (x : J → I → ZMod p)
    (v : J → Option (Fin s) → ℤ)
    (hv : ∀ j i, eval (fun a => aug (M.Y (x j a))) (u j) i = (v j i:ℝ))
    (he : ∀ i, eval (fun j => (b j-b' j)*(v j i:ZMod p)) w = 0) :
    Integral (eval (M.T ∘ locations x) (aggregate w u b b')) := by
  obtain ⟨α,hz⟩ := aug_lift M.hz 0
  simp only [add_zero] at hz
  let X := fun j => eval (fun a => aug (M.Y (x j a))) (u j)
  have H := field_tensor hz w b b' X v hv he
  rw [aggregate,eval_grid]
  have hh (j) :
      eval (fun a : I × ZMod p => (M.T ∘ locations x) (j,a))
        (grid (u j) (fun _ => step (b j) (b' j))) =
      times (aug (M.Z (b j))-aug (M.Z (b' j))) (X j) :=
    grid_tensor (fun a => aug (M.Z a)) (fun i => aug (M.Y (x j i))) (u j)
      (fun _ => step (b j) (b' j)) (fun _ _ => eval_step _ _ _)
  simp_rw [hh]
  exact H

omit [NeZero p] in
theorem integral_menu (B K : ℕ) (hK : 2 ≤ K) (hb : k+2*n ≤ B*K)
    (hr : (B+6)*((r+1)*(s+1)+(d+d)) + 1 ≤ (2^K)^3) :
    ∃ m ≤ (B+6)*((r+1)*(s+1)+(d+d)), ∃ U : Fin m → V,
      ∀ {F : Type} [Fintype F] (f : F → ZMod p × ZMod p) (w : F → ℤ),
      cost w ≤ 2^k → (∀ i, w i ≠ 0 → A (f i)) → Integral (eval (M.T ∘ f) w) →
      IBox (8*K) U (eval (Function.uncurry q ∘ f) w) := by
  let cols := (Fin.elim0 : Fin 0 → Index r s → ℝ)
  obtain ⟨m,hm,U,H⟩ := M.menu_box 0 cols B K hK hb (by simpa using hr)
  refine ⟨m,by simpa using hm,U,?_⟩
  intro F _ f w hw hf ht
  have hz : eval (M.T ∘ f) 0 = 0 := by simp [eval]
  have hh := H f f w 0 hw (by simp [cost]) hf (by simp)
    (by simpa using ht) (by rw [hz];exact IBox.zero _ _)
  simpa using hh

#print axioms tensor_zero
#print axioms integral_menu
end Plane
end Cyclic.Orders.Joint.Menu
end
