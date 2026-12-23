import OrdersArityInduction
import OrdersPinJoint

/-! The same private report is used at two independent
endpoints. The resulting average is the entire spectral
overlap, with no choice of a distinguished frequency. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}
variable {r p : ℕ} [NeZero p] {I : Type} [Fintype I]


def paired (V : ZMod p → ℂ) (a b : ZMod p) := conj (V a) * V b

def sharedMass (f V : ZMod p → ℂ) : ℝ :=
  ∑ ξ, ‖hat f ξ‖^2 * ‖hat V ξ‖^2

lemma paired_frequency (V : ZMod p → ℂ) (ξ : ZMod p) :
    (𝔼 a, 𝔼 b, chi ξ (a-b) * paired V a b).re = ‖hat V ξ‖^2 := by
  let u := fun c => V c * conj (chi ξ c)
  have he (a b : ZMod p) : chi ξ (a-b) * paired V a b = conj (u a) * u b := by
    simp only [paired,chi_sub,u,map_mul,starRingEnd_self_apply]
    ring
  simp only [he,← mul_expect,← expect_mul,← conj_expect]
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rfl

lemma paired_overlap (V f : ZMod p → ℂ) (h : X p r) :
    (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * paired V a b).re =
      sharedMass (der f h) V := by
  simp only [sharedMass,Flag.BoxSmooth.avg_cons,autocorr_expansion,sum_mul,mul_assoc,
    expect_sum_comm,← mul_expect,Complex.re_sum,Complex.re_ofReal_mul,paired_frequency]

lemma atom_le_mass (f V : ZMod p → ℂ) (ξ : ZMod p) :
    ‖hat f ξ‖^2 * ‖hat V ξ‖^2 ≤ sharedMass f V :=
  single_le_sum (f:=fun a => ‖hat f a‖^2 * ‖hat V a‖^2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ ξ)

#print axioms paired_frequency
#print axioms paired_overlap
#print axioms atom_le_mass

end Cyclic.Orders.Joint.Arity
end
