import OrdersFractionDecode

/-! A fixed linear observation of the line data
minus an affine observation of the visible lift has
rank at most the sum of their dimensions. -/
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
lemma line_minus {S : ZMod p → Prop} {v : ZMod p → Vec d} {g : ZMod p → Vec m}
    (hv : LineRank n S v) (T : Vec d →ₗ[ℝ] Vec m)
    (X : ZMod p → Vec r) (L : Vec r →ₗ[ℝ] Vec m) (u : Vec m)
    (hg : ∀ x, S x → g x = T (v x) - (u + L (X x))) :
    LineRank (n+r) S g := by
  obtain ⟨k,hk,F,c,hF⟩ := hv
  let M := (T.comp F).comp (Axis.fst k r) - L.comp (Axis.snd k r)
  refine ⟨k+r,Nat.add_le_add_right hk _,M,T c-u,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := hF x hx
  refine ⟨Fin.append z (X x),?_⟩
  simp only [hg x hx,hz,M,LinearMap.sub_apply,LinearMap.comp_apply,
    Axis.fst_append,Axis.snd_append,map_add]
  abel

def Raw.test : Vec d →ₗ[ℝ] Vec R.l :=
  LinearMap.pi fun i => (R.q:ℝ) • dot (cast d (R.v i))

def Raw.resolved (x y : ZMod p) : Vec R.l :=
  fun i => (R.P i).eval (Z x) (Y y)

lemma Raw.subtract {x y : ZMod p} (hx : D (x,y)) :
    cast R.l (R.z x y) = R.test (f x y) - R.resolved x y := by
  funext i
  change (R.z x y i:ℝ) = R.q * dot (cast d (R.v i)) (f x y) - (R.P i).eval (Z x) (Y y)
  rw [Periods.dot_apply]
  change _ = R.q * (∑ j, (R.v i j:ℝ)*f x y j) - _
  rw [R.equation x y hx,add_sub_cancel_left]

#print axioms line_minus
#print axioms Raw.subtract

end Cyclic.Orders.Joint.Fraction
end
