import OrdersArityHits

/-! The report may have an unknown phase at a
fixed label tuple. Mean approximation to the original
character up to that phase gives mass at the original
frequency. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n b p : ℕ} [NeZero p] {f : ZMod p → ℝ}
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
variable {I : Type} [Fintype I] {m a : ℕ}


lemma near_character (V : ZMod p → ℂ) (u : ZMod p) (z : ℂ) :
    ‖z - hat V u‖ ≤ 𝔼 x, ‖z*chi u x - V x‖ := by
  have he (x : ZMod p) :
      z - V x * conj (chi u x) = (z*chi u x - V x) * conj (chi u x) := by
    rw [sub_mul,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,
      one_pow,Complex.ofReal_one,mul_one]
  have ha : z - hat V u = 𝔼 x, (z*chi u x - V x) * conj (chi u x) := by
    simp_rw [← he]
    rw [expect_sub_distrib,Fintype.expect_const,hat]
  rw [ha]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect fun x _ => ?_)
  rw [norm_mul,Complex.norm_conj,norm_chi,mul_one]

theorem mass_of_accuracy (V : ZMod p → ℂ) (u : ZMod p) (z : ℂ)
    (he : eps a + (𝔼 x, ‖z*chi u x - V x‖) ≤ ‖z‖) :
    eps (a*2) ≤ ‖hat V u‖^2 := by
  have h := he.trans (norm_le_norm_sub_add z (hat V u))
  have hh := near_character V u z
  rw [eps_pow]
  exact pow_le_pow_left₀ (eps_pos a).le (by linarith only [h,hh]) _

#print axioms near_character
#print axioms mass_of_accuracy

end Cyclic.Orders.Joint.Arity
end
