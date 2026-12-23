import OrdersReturnTwoReference

/-! Encode the first tag and the tags local to each
row independently. For both levels the number of bits is linear
in the original parameter. -/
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


def joined {X Y : Type} (P : X → ZMod p → ℝ) (T : ZMod p → Y → ℝ)
    (i : ZMod p → X) (j : ZMod p → ZMod p → Y) : Row 2 (ZMod p) ℝ :=
  fun z => P (i (z 0)) (z 1) + T (z 0) (j (z 0) (z 1))

omit [NeZero p] in
theorem tag {X Y : Type} [Fintype X] [Fintype Y] (P : X → ZMod p → ℝ) (T : ZMod p → Y → ℝ)
    (i : ZMod p → X) (j : ZMod p → ZMod p → Y)
    (hx : Fintype.card X ≤ 2^N) (hy : Fintype.card Y ≤ 2^N) :
    D 2 N (joined P T i j) := by
  let σ : X → Idx N := Fin.castLE hx ∘ Fintype.equivFin X
  let τ : Y → Idx N := Fin.castLE hy ∘ Fintype.equivFin Y
  have hs : Function.Injective σ :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  have ht : Function.Injective τ :=
    (Fin.castLE_injective _).comp (Fintype.equivFin _).injective
  let A := Function.extend σ P 0
  let B := fun x => Function.extend τ (T x) 0
  refine Ordered.D_succ.mpr ⟨fun u z => A u (z 0),?_⟩
  intro x
  refine ⟨σ (i x),Ordered.D_succ.mpr ⟨fun v _ => B x v,?_⟩⟩
  intro y
  refine ⟨τ (j x y),Ordered.D_zero.mpr ?_⟩
  have ha : A (σ (i x)) = P (i x) := hs.extend_apply _ _ _
  have hb : B x (τ (j x y)) = T x (j x y) := ht.extend_apply _ _ _
  change P (i x) y + T x (j x y) - A (σ (i x)) y - B x (τ (j x y)) = 0
  rw [ha,hb];abel

#print axioms tag
end Cyclic.Orders.Joint.ReturnTwo
end
