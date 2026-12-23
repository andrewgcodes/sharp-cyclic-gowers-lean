import OrdersReturnTwoDrop

/-! Select one representative for every vertical
class of a retained row. The reference row is shared across all
first inputs. -/
noncomputable section
namespace Cyclic.Orders.Joint.ReturnTwo
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Stencil (GoodRows)
open Ordered (D Row)
open Denom.Exact (ev)
open Stack (Family uncurryRow)
variable {a s N : ℕ} {W : Vec d} {V : Vec m} {f : ZMod p → ZMod p → ℝ}
    {S : ZMod p → Prop} {o : ZMod p}


def Partial (k b : ℕ) (f : ZMod p → ZMod p → ℝ)
    (S : ZMod p → Prop) (o : ZMod p) (V : Vec m) :=
  ∃ (T : ZMod p → Idx k → ℝ) (u : ZMod p → ZMod p → Idx k),
    ∀ x, S x → ∀ y, IBox b V ((f x y - f o y) - T x (u x y))

theorem partial_return (h : GoodRows k b a f 1 S o V) : Partial k b f S o V := by
  have aux (x) : ∃ (T : Idx k → ℝ) (u : ZMod p → Idx k),
      S x → ∀ y, IBox b V ((f x y - f o y) - T (u y)) := by
    by_cases hx : S x
    · obtain ⟨u,hu⟩ := h.2 x hx
      let r := Function.invFun u
      refine ⟨fun i => f x (r i)-f o (r i),u,fun _ y => ?_⟩
      simpa only [one_smul] using
        hu y (r (u y)) (Function.invFun_eq (f:=u) (Set.mem_range_self y)).symm
    exact ⟨0,fun _ => ⟨0,by positivity⟩,fun hz => False.elim (hx hz)⟩
  choose T u ht using aux
  exact ⟨T,u,ht⟩

#print axioms partial_return
end Cyclic.Orders.Joint.ReturnTwo
end
