import OrdersArrayLiftInputs

/-! Substitute the sample polynomials into a mixed
law of the original model. The resulting coefficients are
rational weighted expressions in the two input vectors. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {l : ℕ}
variable {e : ℕ} {u : Fin e → ℕ}


theorem cross_substitute {F : Vec d → Vec d → ℝ} (hf : Cross w k F)
    {P Q : Fin d → PolyExpr e m}
    (hp : ∀ a, PolyWord u (w a) (P a)) (hq : ∀ a, PolyWord u (w a) (Q a)) :
    ∃ R : PolyExpr e m, PolyWord u k R ∧ ∀ x y z,
      eval z (R x y) = F (fun a => eval z (P a x y)) (fun a => eval z (Q a x y)) := by
  induction hf with
  | zero => exact ⟨fun _ _ => 0,PolyWord.zero,fun _ _ _ => map_zero _⟩
  | pair a b =>
    exact ⟨fun x y => P a x y * Q b x y,(hp a).mul (hq b),fun _ _ _ => map_mul _ _ _⟩
  | left a _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    exact ⟨fun x y => P a x y * R x y,(hp a).mul hr,fun x y z => by rw [map_mul,he]⟩
  | right a _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    exact ⟨fun x y => Q a x y * R x y,(hq a).mul hr,fun x y z => by rw [map_mul,he]⟩
  | scale q _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    exact ⟨fun x y => C (q:ℝ) * R x y,hr.scale q,
      fun x y z => by rw [map_mul,eval_C,he]⟩
  | add _ _ ih ig =>
    obtain ⟨R,hr,he⟩ := ih
    obtain ⟨S,hs,he'⟩ := ig
    exact ⟨fun x y => R x y + S x y,hr.add hs,fun x y z => by rw [map_add,he,he']⟩
  | mono h _ ih =>
    obtain ⟨R,hr,he⟩ := ih
    exact ⟨R,hr.mono h,he⟩

#print axioms cross_substitute

end Cyclic.Orders.Joint.ArrayLift
end
