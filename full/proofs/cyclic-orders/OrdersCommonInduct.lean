import OrdersCommonExact
import OrdersApexCommon
import OrdersApexDescend
import OrdersShortCommonDirect
import OrdersMomentsCommonBase
import OrdersMomentsDirect
import OrdersShortAgreement

/-! The list-depth induction never invokes sparse agreement.
At a fixed depth it treats every positive order and every exponent
of the prime-power source at once. -/
noncomputable section
namespace Cyclic.Orders.Agreement
set_option autoImplicit false

def FaceStep : Prop :=
  ∀ {e k a b : ℕ}, 1 ≤ e → 1 ≤ k → Exact (e-1) a b → CommonFaces e k a b

theorem common_induct (step : FaceStep) (e k a b : ℕ) (hk : 1 ≤ k) :
    Common e k a b := by
  induction e generalizing k a with
  | zero => exact common_base hk
  | succ e ih =>
    have he := exact_of_propagation e a b (ih (e+1) a (by omega)) (propagation e (e+1) (by omega))
    have hf := step (e := e+1) (by omega) hk he
    by_cases h : k ≤ e+1+1
    · exact common_from_direct (by omega) hk (common_direct (by omega) hk h hf) (ih k a hk)
    have hcov : a ≤ a*(k-1) := Nat.le_mul_of_pos_right _ (by omega)
    exact common_from_cover (by omega) (by omega)
      (common_cover (e+1) k a b (by omega) (by omega) hcov hf)
      (ih k (a*(k-1)) hk)

theorem lower_induct (step : FaceStep) (e a b : ℕ) : Exact e a b :=
  exact_of_propagation e a b (common_induct step e (e+1) a b (by omega))
    (propagation e (e+1) (by omega))

#print axioms common_induct
#print axioms lower_induct
end Cyclic.Orders.Agreement
end
