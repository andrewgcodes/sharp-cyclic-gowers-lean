import OrdersTensorRealized

/-! A real bilinear evaluation of one Freiman
coordinate and one separately Freiman complementary pair is
separately Freiman in all three positions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
variable {S} {i : Fin 3}
    {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]


theorem separate_product {X : ZMod p → U} {G : ZMod p → ZMod p → V}
    (L : U →ₗ[ℝ] V →ₗ[ℝ] W) (hx : Freiman (used D i) X)
    (hg : Separate (fun z => shadow D i z.1 z.2) G) :
    Separate3 D (fun t => L (X (entry i t)) (G (companion i t).1 (companion i t).2)) := by
  have h₀ (a b : ZMod p) :
      Freiman (fun z => D (point i a b z)) (fun z => L (X z) (G a b)) := by
    intro x y z w ha hb hc hd he
    have hm (t : ZMod p) (ht : D (point i a b t)) : used D i t :=
      ⟨_,ht,(TripleSlope.on_line i (a,b) t).2⟩
    have h := congrArg (fun u => L u (G a b))
      (hx x y z w (hm x ha) (hm y hb) (hm z hc) (hm w hd) he)
    simpa only [map_add,LinearMap.add_apply] using h
  have h₁ (t b : ZMod p) : Freiman (fun x => D (point i x b t))
      (fun x => L (X t) (G x b)) := by
    intro x y z w ha hb hc hd he
    rw [← map_add,← map_add,hg.2 b x y z w ⟨t,ha⟩ ⟨t,hb⟩ ⟨t,hc⟩ ⟨t,hd⟩ he]
  have h₂ (t a : ZMod p) : Freiman (fun x => D (point i a x t))
      (fun x => L (X t) (G a x)) := by
    intro x y z w ha hb hc hd he
    rw [← map_add,← map_add,hg.1 a x y z w ⟨t,ha⟩ ⟨t,hb⟩ ⟨t,hc⟩ ⟨t,hd⟩ he]
  fin_cases i
  · exact ⟨h₀,h₁,h₂⟩
  · exact ⟨h₁,h₀,fun x y => h₂ y x⟩
  exact ⟨fun y z => h₁ z y,fun x z => h₂ z x,h₀⟩

#print axioms separate_product

end Cyclic.Orders.Joint.Response
end
