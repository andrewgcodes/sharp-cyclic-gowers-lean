import OrdersStarLabel

/-! Fixing the ordinary tensor determines the residues of the
hidden word. The remaining cost depends only on the hidden length
and the number of coordinates, even for unbounded outputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {X Y J I H V : Type} [AddCommGroup V] [Fintype J] {d n l k p r s : ℕ}

lemma Integral.sub {x y : I → ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (x-y) := by rw [sub_eq_add_neg];exact hx.add hy.neg

lemma hidden_price [Fintype H] (M : Sheet I H V d) (T : X → I → ℝ) (F : X → V)
    (h : ∀ x, ∃ e : H → ℝ, Bounded n e ∧ Integral (e - M.Q (T x)) ∧
      F x = M.read (T x,e)) :
    Price ((n+2)*Fintype.card H) (fun x y => T x = T y → F x = F y) := by
  choose e hb hi hv using h
  apply (bounded_price e hb).weaken le_rfl
  intro x y hxy hT
  have h' := (hi x).sub (hi y)
  rw [hT,sub_sub_sub_cancel_right] at h'
  rw [hv,hv,hT,hxy h']

namespace Plane
variable [Module ℝ V] {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

theorem tag (M : Plane p r s d n A q) (z : X → J → ZMod p × ZMod p) (u : X → J → ℤ)
    (hu : ∀ x, cost (u x) ≤ 2^k)
    (ha : ∀ x j, u x j ≠ 0 → A (z x j)) :
    Price ((k+2*n+2)*d) (fun x y =>
      eval (M.T ∘ z x) (u x) = eval (M.T ∘ z y) (u y) →
      eval (Function.uncurry q ∘ z x) (u x) = eval (Function.uncurry q ∘ z y) (u y)) := by
  let c := (Fin.elim0 : Fin 0 → Index r s → ℝ)
  have hh := hidden_price (n:=k+2*n) (M.model 0 c)
    (fun x => eval (M.T ∘ z x) (u x))
    (fun x => eval (Function.uncurry q ∘ z x) (u x)) (fun x => by
      obtain ⟨e,_,h₁,h₂,h₃⟩ := M.measure 0 c _ _ (hu x) (ha x)
      exact ⟨e,h₁,h₂,h₃⟩)
  rw [Fintype.card_fin] at hh
  exact hh

#print axioms tag
end Plane
end Cyclic.Orders.Joint.Menu
end
