import OrdersDecodeCoarse
import OrdersScaleOutput
import OrdersUnitsNearFourReadForms

/-! One ordinary lift stack for each variable. Both directed
terms are evaluated on these same two stacks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Decode
open Finset
open NearFour (Vec Lifts BiAffine)
open NearFour.Slope (Y read Gap)
open NearFour.Metric (Close)
open Drift (Space step real project)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d p m n b c r s : ℕ} {U : Vec d} {W : Submodule ℝ (Vec d)} {R B : ℝ}
open NearFour.PairProof (front back front_append back_append)
open Cyclic.Orders.Joint.Scale (Term)

def merge (P : BiAffine m r) (Q : BiAffine n r) : BiAffine (m+r) (n+r) where
  const := P.const + Q.const
  left := P.left.comp (front m r) + Q.right.comp (back m r)
  right := Q.left.comp (front n r) + P.right.comp (back n r)
  bil := P.bil.compl₁₂ (front m r) (back n r) +
    Q.bil.flip.compl₁₂ (back m r) (front n r)

theorem merge_eval (P : BiAffine m r) (Q : BiAffine n r)
    (w : Vec m) (z : Vec n) (x y : Vec r) :
    (merge P Q).eval (Fin.append w x) (Fin.append z y) = P.eval w y + Q.eval z x := by
  simp only [merge,BiAffine.eval,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.compl₁₂_apply,LinearMap.flip_apply,front_append,back_append]
  ring

def axis (M : Term p r b (Y d)) (D : Vec r →ₗ[ℝ] Vec r) (a : ℕ) (L : Y d →ₗ[ℝ] ℝ) :=
  NearFour.Slope.WordRead.form D M.c M.linear (a • L)

theorem axis_eval (M : Term p r b (Y d)) (D : Vec r →ₗ[ℝ] Vec r) (a : ℕ)
    (L : Y d →ₗ[ℝ] ℝ) (X : ZMod p → Vec r) (u : ZMod p → Coeff r)
    (hu : ∀ x i, (u x i:ℝ) = D (X x) i) (x y : ZMod p) :
    (axis M D a L).eval (M.Z x) (X y) = L (a • M.form u x y) := by
  rw [axis,NearFour.Slope.WordRead.form_eval,
    NearFour.Slope.WordRead.integer_eval _ _ _ _ _ (hu y),LinearMap.smul_apply,map_nsmul]
  rfl

#print axioms axis_eval
end Cyclic.Orders.Joint.Decode
end
