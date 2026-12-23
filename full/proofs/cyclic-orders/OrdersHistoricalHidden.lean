import OrdersHistoricalFlip

/-! Store the actual separately Freiman error of each chart.
On a word annihilating the ordinary list the full value equals
the measured one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Separate)
namespace Plane
variable {p r s d n l b : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
  {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}

def hidden (M : Plane p r s d n A q) (a x : ZMod p) :=
  q a x - M.P.eval (M.Z a) (M.Y x)

theorem measured (h : Response.Chart n l A q) :
    ∃ r s d, d ≤ l ∧ ∃ M : Plane p r s d n A q, Separate A M.hidden := by
  obtain ⟨r,s,d,Z,Y,U,P,Q,I,hZ,hY,hd,hI,he,hv⟩ := h
  choose! E hb hr hh using hv
  let M : Plane p r s d n A q :=
    ⟨Z,Y,U,P,Q,E,hZ,hY,hb,hr,fun a x ha => by rw [he _ _ ha,hh _ _ ha]⟩
  have H (a x) (ha : A (a,x)) : M.hidden a x = I a x := by
    change q a x - P.eval (Z a) (Y x) = _
    rw [he a x ha,add_sub_cancel_left]
  refine ⟨r,s,d,hd,M,?_,?_⟩
  · intro a x y z t hx hy hz ht heq
    rw [H _ _ hx,H _ _ hy,H _ _ hz,H _ _ ht]
    exact hI.1 a _ _ _ _ hx hy hz ht heq
  intro a x y z t hx hy hz ht heq
  change M.hidden x a + M.hidden y a = M.hidden z a + M.hidden t a
  rw [H _ _ hx,H _ _ hy,H _ _ hz,H _ _ ht]
  exact hI.2 a _ _ _ _ hx hy hz ht heq

def linear (M : Plane p r s d n A q) : (Index r s → ℝ) →+ V where
  toFun := read M.P
  map_zero' := read_zero M.P
  map_add' := read_add M.P

variable {J : Type} [Fintype J]

theorem projection (M : Plane p r s d n A q) (a : ZMod p)
    (x : J → ZMod p) (w : J → ℤ) (hy : eval (fun j => aug (M.Y (x j))) w = 0) :
    eval (M.hidden a ∘ x) w = eval (q a ∘ x) w := by
  have h : eval (fun j => times (aug (M.Z a)) (aug (M.Y (x j)))) w = 0 :=
    (right_sum _ _ _).trans (by rw [hy];exact map_zero (rightMul _))
  have H := eval_map M.linear (fun j => times (aug (M.Z a)) (aug (M.Y (x j)))) w
  rw [h,map_zero] at H
  change eval (fun j => read M.P (tensor (M.Z a) (M.Y (x j)))) w = 0 at H
  simp_rw [read_tensor] at H
  change eval (fun j => q a (x j) - M.P.eval (M.Z a) (M.Y (x j))) w = _
  rw [eval_sub,H,sub_zero]
  rfl

lemma transpose_hidden (M : Plane p r s d n A q) (x a : ZMod p) :
    M.transpose.hidden x a = M.hidden a x := by
  change q a x - (swapForm M.P).eval (M.Y x) (M.Z a) = _
  rw [swapped]
  rfl

#print axioms measured
#print axioms projection
end Plane
end Cyclic.Orders.Joint.Menu
end
