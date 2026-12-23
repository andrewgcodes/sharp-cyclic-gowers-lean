import OrdersFractionJoint

/-! The selected raw equations respect additive
squares after the two visible cuts. No individual digit
of an integer word is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Fraction
open Finset Module
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open NearFour.Exact.Periods (dot Frame)
open NearFour.Exact.KernelGrid (cast cast_integral cast_surj)
open Sharp (eps)
open Coord (integral)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
open Tall (labelExp wordExp entropyExp)
variable [Tall.Scale]
variable {d r s p l n m B A t : ℕ} {U : Vec d}
open NearFour.Exact.Pivot (axis row eval_expansion combine eval_combine)
variable {D : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s} {f : ZMod p → ZMod p → Vec d}
variable {h : ℕ} (R : Raw A t D Z Y f)


omit [Tall.Scale] in
lemma cast_reflects {x y : Fin d → ℤ} (h : cast d x = cast d y) : x = y :=
  funext fun i => Int.cast_injective (α:=ℝ) (congrFun h i)

omit [Tall.Scale] in
lemma freiman_subtract {S : ZMod p → Prop} {u : ZMod p → Vec d}
    {g : ZMod p → Vec l} (z : ZMod p → Fin l → ℤ) (L : Vec d →ₗ[ℝ] Vec l)
    (hu : Freiman S u) (hg : Freiman S g)
    (hz : ∀ x, S x → cast l (z x) = L (u x) - g x) : Freiman S z := by
  intro x y w v hx hy hw hv he
  apply cast_reflects
  rw [map_add,map_add,hz x hx,hz y hy,hz w hw,hz v hv,sub_add_sub_comm,
    sub_add_sub_comm (L (u w)),← map_add,← map_add,hu x y w v hx hy hw hv he,
    hg x y w v hx hy hw hv he]

lemma Raw.separate (hf : Separate D f)
    (hz : Freiman (fun x => ∃ y, D (x,y)) Z) (hy : Freiman (fun y => ∃ x, D (x,y)) Y) :
    Separate D R.z := by
  constructor
  · intro x
    refine freiman_subtract (R.z x) R.test (hf.1 x) (g:=R.resolved x) ?_
      (fun y h => R.subtract h)
    have hY : Freiman (fun y => D (x,y)) Y :=
      fun _ _ _ _ h₁ h₂ h₃ h₄ => hy _ _ _ _ ⟨x,h₁⟩ ⟨x,h₂⟩ ⟨x,h₃⟩ ⟨x,h₄⟩
    intro a b c d ha hb hc hd he
    funext i
    simpa only [Pi.add_apply,Raw.resolved,Periods.eval_flip] using
      Axis.freiman_eval hY (Periods.flip (R.P i)) (Z x) a b c d ha hb hc hd he
  intro y
  refine freiman_subtract (fun x => R.z x y) R.test (hf.2 y)
    (g:=fun x => R.resolved x y) ?_ (fun x h => R.subtract h)
  have hZ : Freiman (fun x => D (x,y)) Z :=
    fun _ _ _ _ h₁ h₂ h₃ h₄ => hz _ _ _ _ ⟨y,h₁⟩ ⟨y,h₂⟩ ⟨y,h₃⟩ ⟨y,h₄⟩
  intro a b c d ha hb hc hd he
  funext i
  exact Axis.freiman_eval hZ (R.P i) (Y y) a b c d ha hb hc hd he

#print axioms cast_reflects
#print axioms freiman_subtract
#print axioms Raw.separate

end Cyclic.Orders.Joint.Fraction
end
