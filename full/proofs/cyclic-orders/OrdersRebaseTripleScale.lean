import OrdersRebaseTripleRead
import SharpGowersPeaks

/-! Conjugate and scale the decoder only once, after the
whole joint domain has been included. A single lost bit beyond
the Lipschitz exponent bounds the full norm. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
open Shear (CubicForm QuadraticForm combined jointPoint total)
variable {N p n C d r s : ℕ} {B : ℝ}
variable {U : JointTime N p → Vec r} {V : JointTime N p → Vec s}
variable {w : JointTime N p → ℂ} {F : CubicForm r} {H : QuadraticForm s}
open scoped ComplexConjugate
open Gowers (corr)
open Sharp (eps)
variable {G : Nil.Model d} {D : Vec d → ℂ} {a b c : Vec d} {m l : ℕ}


def scaleRead (l : ℕ) (D : Vec d → ℂ) (x : Vec d) := (eps (l+1) : ℂ) * conj (D x)

lemma norm_allowance (l : ℕ) : eps (l+1) * (1+(2:ℝ)^l) ≤ 1 := by
  rw [eps,one_div,inv_mul_le_iff₀ (by positivity),pow_succ,mul_one,mul_two]
  exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl

theorem scale_decoder (h : G.Decoder 1 ((2:ℝ)^l) D) :
    G.Decoder (eps (l+1)) (eps (l+1)*2^l) (scaleRead l D) := by
  have hc : G.Decoder 1 ((2:ℝ)^l) (fun x => conj (D x)) := by
    refine ⟨fun x => by rw [Complex.norm_conj]; exact h.1 x,fun x y => ?_⟩
    rw [← map_sub,Complex.norm_conj]
    exact h.2 x y
  have hs := hc.scale (eps (l+1) : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (Sharp.Select.eps_pos _).le,mul_one] at hs
  exact hs

theorem scale_norm (h : G.Decoder 1 ((2:ℝ)^l) D) (x : Vec d) :
    ‖scaleRead l D x‖ + eps (l+1)*2^l ≤ 1 := by
  have hh := norm_allowance l
  rw [mul_add,mul_one] at hh
  exact (add_le_add ((scale_decoder h).1 x) le_rfl).trans hh

#print axioms norm_allowance
#print axioms scale_decoder
#print axioms scale_norm

end Cyclic.Orders.Joint.Rebase
end
