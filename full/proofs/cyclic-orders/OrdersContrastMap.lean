import OrdersWallQuadRaw

/-! Measure the difference between two transverse
discrepancies by one additive map on functions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Sharp (eps)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Contrast
variable {p d n : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : Point (ZMod p) → Prop}
    {f : Point (ZMod p) → G} {q : Point (ZMod p)}
    {X : ZMod p → ZMod p → Point (ZMod p)} {x y : ZMod p}

def along (f : Point (ZMod p) → G) (X : ZMod p → ZMod p → Point (ZMod p))
    (q : Point (ZMod p)) (x : ZMod p) :=
  alt4 (f ∘ X x) q

def difference (X : ZMod p → ZMod p → Point (ZMod p)) (q : Point (ZMod p))
    (x y : ZMod p) : (Point (ZMod p) → G) →+ G :=
  AddMonoidHom.mk' (fun f => along f X q x - along f X q y) (by
    intro f g
    simp only [along,alt4,Function.comp_apply,Pi.add_apply]
    abel)

theorem pair (h : Close π R (along f X q x)) (h' : Close π R (along f X q y)) :
    Close π (R+R) (difference X q x y f) :=
  Rectify.sub h h'

theorem four (hx : Quad (D ∘ X x) q) (hy : Quad (D ∘ X y) q)
    (hf : ∀ z, D (X x z) → D (X y z) → Close π R (f (X x z) - f (X y z))) :
    Close π ((R+R)+(R+R)) (difference X q x y f) := by
  have h := Rectify.sub ((hf _ hx.1 hy.1).add (hf _ hx.2.1 hy.2.1))
    ((hf _ hx.2.2.1 hy.2.2.1).add (hf _ hx.2.2.2 hy.2.2.2))
  simp only [difference,AddMonoidHom.mk'_apply,along,alt4,Function.comp_apply]
  convert h using 1
  abel

#print axioms pair
#print axioms four
end Contrast
end Cyclic.Orders.Joint.Response
end
