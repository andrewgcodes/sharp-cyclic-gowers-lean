import OrdersStarVisible

/-! For a measured pair one conditional tag suffices, even
if the output is a vector of unbounded real values. A fixed
second position is a special case. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


open NearFour (Lifts)
variable {J V : Type} [Fintype J] [AddCommGroup V] [Module ℝ V]
  {p n d r s b k : ℕ} [Fact (Nat.Prime p)]

def starPrice (k n b r d l : ℕ) := (k+n+1+2)*(l*(r+1)) + (b+k+2*n+2)*d

def row (u : J → ZMod p → ℤ) (w : J → ℤ) (q : J → ZMod p → V) :=
  eval (Function.uncurry q) (grid w u)

namespace Plane
variable {A : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → V}
  {S : J → ZMod p → Prop} (M : Plane p r s d n A q)

theorem pair_price (u : ∀ t : ZMod p, ∀ j, Walk (S j) k t)
    (x : J → ZMod p) (w : J → ℤ) (j₀ : J) (hw : cost w ≤ 2^b)
    (ha : ∀ j, w j ≠ 0 → ∀ a, S j a → A (a,x j))
    (hy : eval (fun j => aug (M.Y (x j))) w = 0) :
    Price (starPrice k n b r d (Fintype.card J))
      (fun t v => row (fun j => (u t j).coeff) w (fun j a => q a (x j)) =
        row (fun j => (u v j).coeff) w (fun j a => q a (x j))) := by
  let z := fun i : J × ZMod p => (i.2,x i.1)
  let W := fun t j => (u t j).coeff
  have hcost (t) := grid_cost w (W t) hw (fun j => (u t j).bound)
  have hA (t) : Supported (A ∘ z) (grid w (W t)) :=
    grid_domain (A:=A ∘ z) fun j hj a h => ha j hj a ((u t j).domain a h)
  have hh := M.tag (fun _ => z) (fun t => grid w (W t)) hcost hA
  obtain ⟨a,ha'⟩ := aug_lift M.hz 0
  simp only [add_zero] at ha'
  have hv := visible_price u (fun i => aug (M.Z i)) j₀ ha' (fun i => aug_le (M.hz.bound i))
  rw [Fintype.card_option,Fintype.card_fin] at hv
  apply (hv.both hh).weaken le_rfl
  rintro t v ⟨hvisible,hhidden⟩
  apply hhidden
  apply sub_eq_zero.mp
  let X := fun i => aug (M.Z i)
  let Y := fun j => aug (M.Y (x j))
  have h := diff_tensor X Y w (W t) (W v)
    (x:=eval X (W t j₀) - eval X (W v j₀)) (fun j _ => hvisible j)
  rw [show eval Y w = 0 from hy] at h
  exact h.trans (map_zero (rightMul _))

#print axioms pair_price
end Plane
end Cyclic.Orders.Joint.Menu
end
