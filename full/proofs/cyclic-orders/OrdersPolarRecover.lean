import OrdersPolarSource
import OrdersGowersFlagTrack

/-! Take one genuinely heavy atom on a popular
subset of the mask. The same original function determines
all of the new derivative coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open Response (Point toSteps)
variable {n : ℕ}


theorem recover_marked [NeZero p] {f : ZMod p → ℂ} (hf : Bdd f) (hn : 1 ≤ n)
    {E : X p r → Prop} {V : X p r → Vec m →ₗ[ℝ] ℝ}
    (h : Strong n (marked E f) γ χ V) :
    ∃ (T : X p r → Prop) (η : X p r → ZMod p), eps n ≤ Cube.pr T ∧
      ∀ x, T x → E x ∧ eps n ≤ ‖hat (der f x) (η x)‖ ∧ Tracks γ χ (2^n) (V x) (η x) := by
  let T := good n (marked E f) γ χ V
  have hw (x) : ∃ η, T x → E x ∧ eps n ≤ ‖hat (der f x) η‖ ∧ Tracks γ χ (2^n) (V x) η := by
    by_cases hx : T x
    · obtain ⟨he,hh⟩ := (marked_good E f V x).mp hx
      obtain ⟨η,ht,ha⟩ := Weights.choose (der_bound hf x) (P:=Tracks γ χ (2^n) (V x)) hn hh
      exact ⟨η,fun _ => ⟨he,ha,ht⟩⟩
    exact ⟨0,fun hp => (hx hp).elim⟩
  choose η hη using hw
  exact ⟨T,η,h,hη⟩

#print axioms recover_marked

end Cyclic.Orders.Joint.Polarize
end
