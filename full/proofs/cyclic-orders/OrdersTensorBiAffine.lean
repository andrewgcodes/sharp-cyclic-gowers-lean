import OrdersTensorProduct

/-! Control the real opposite-pair portion of a
slope before its final contraction. The proof uses only
the visible Freiman cuts. -/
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


lemma biaffine_pair {P : Opposite p r} (h : P.Ordinary D i)
    (B : MetricWord.BiForm V P.a P.b) :
    Separate (fun z => shadow D i z.1 z.2)
      (fun x y => B.eval (P.X x) (P.Y y)) := by
  constructor
  · intro a x y z w hx hy hz hw he
    have hh := h.2 x y z w (used_pair hx).2 (used_pair hy).2
      (used_pair hz).2 (used_pair hw).2 he
    have h₁ := congrArg B.right hh
    have h₂ := congrArg (B.bil (P.X a)) hh
    simp only [map_add] at h₁ h₂
    simp only [MetricWord.BiForm.eval]
    apply sub_eq_zero.mp
    convert (show (B.right (P.Y x) + B.right (P.Y y) -
      (B.right (P.Y z) + B.right (P.Y w))) +
      (B.bil (P.X a) (P.Y x) + B.bil (P.X a) (P.Y y) -
      (B.bil (P.X a) (P.Y z) + B.bil (P.X a) (P.Y w))) = 0 by rw [h₁,h₂];abel) using 1
    abel
  intro b x y z w hx hy hz hw he
  have hh := h.1 x y z w (used_pair hx).1 (used_pair hy).1
    (used_pair hz).1 (used_pair hw).1 he
  have h₁ := congrArg B.left hh
  have h₂ := congrArg (fun u => B.bil u (P.Y b)) hh
  simp only [map_add,LinearMap.add_apply] at h₁ h₂
  simp only [MetricWord.BiForm.eval]
  apply sub_eq_zero.mp
  convert (show (B.left (P.X x) + B.left (P.X y) -
    (B.left (P.X z) + B.left (P.X w))) +
    (B.bil (P.X x) (P.Y b) + B.bil (P.X y) (P.Y b) -
    (B.bil (P.X z) (P.Y b) + B.bil (P.X w) (P.Y b))) = 0 by rw [h₁,h₂];abel) using 1
  abel

lemma Sheet.Ordinary.single (h : S.Ordinary D) (i : Fin 3) :
    Separate3 D ((S.slope i).ordinary S.X i) :=
  separate_product (X:=S.X) ((S.slope i).factor • contractLin (S.slope i).A)
    (h i none) (biaffine_pair (h.new_pair i) (S.slope i).P)

#print axioms biaffine_pair
#print axioms Sheet.Ordinary.single

end Cyclic.Orders.Joint.Response
end
