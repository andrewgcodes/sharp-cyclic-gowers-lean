import OrdersAritySparsePower

/-! After choosing one common positive power,
undo its effect on the frequency by permuting the entire
clock variable. The report itself need not be a character. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {n j : ℕ} {z : ℂ}
variable {p : ℕ} [Fact (Nat.Prime p)] {Y : Type} [Fintype Y] [Nonempty Y]


def powered (j : ℕ) (V : ZMod p → ℂ) (x : ZMod p) :=
  V ((j:ZMod p)⁻¹*x)^j

lemma chi_scale (j : ℕ) (a x : ZMod p) : chi a x ^ j = chi a ((j:ZMod p)*x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,chi_add]

lemma power_hat (hj : (j:ZMod p) ≠ 0) (V : ZMod p → ℂ) (a : ZMod p) :
    (𝔼 y, ((V y * conj (chi a y))^j).re) = (hat (powered j V) a).re := by
  rw [hat,Complex.re_expect]
  refine Fintype.expect_equiv (Equiv.mulLeft₀ (j:ZMod p) hj) _ _ fun y => ?_
  change _ = (V ((j:ZMod p)⁻¹ * (j*y))^j * conj (chi a (j*y))).re
  rw [inv_mul_cancel_left₀ hj,mul_pow,← map_pow,chi_scale]

def discrepancyAt (E : Y → Prop) (ξ : Y → ZMod p) (V : Y → ZMod p → ℂ)
    (x : Y × ZMod p) : ℂ :=
  if E x.1 then V x.1 x.2 * conj (chi (ξ x.1) x.2) else 0

omit [Fintype Y] [Nonempty Y] in
lemma discrepancy_error {E : Y → Prop} (ξ : Y → ZMod p) (V : Y → ZMod p → ℂ)
    {x : Y × ZMod p} (hx : E x.1) :
    ‖discrepancyAt E ξ V x - 1‖ = ‖V x.1 x.2 - chi (ξ x.1) x.2‖ := by
  have h (u v : ℂ) (hv : ‖v‖ = 1) : ‖u*conj v-1‖ = ‖u-v‖ := by
    have he : (u-v)*conj v = u*conj v-1 := by
      rw [sub_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv,one_pow,Complex.ofReal_one]
    rw [← he,norm_mul,Complex.norm_conj,hv,mul_one]
  rw [discrepancyAt,if_pos hx]
  exact h _ _ (norm_chi _ _)

#print axioms chi_scale
#print axioms power_hat
#print axioms discrepancy_error

end Cyclic.Orders.Joint.Arity
end
