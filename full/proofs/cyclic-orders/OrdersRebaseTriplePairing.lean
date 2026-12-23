import OrdersRebaseTripleScale

/-! The same normalization preserves the real cutoff on
every shifted evaluation. Its exact cost in the original
correlation is independent of the low modulus. -/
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


variable [NeZero N] {f g : ZMod N → ℂ}

theorem scale_pairing (l : ℕ) (he : ∀ x, D (G.orbit a x) = g x)
    (hc : eps m ≤ corr f g) :
    eps (l+1+m) ≤ ‖𝔼 x, f x * conj (scaleRead l D (G.orbit a x))‖ := by
  have ht (x : ZMod N) : f x * conj (scaleRead l D (G.orbit a x)) =
      (eps (l+1) : ℂ) * (f x * g x) := by
    rw [scaleRead,he,map_mul,Complex.conj_ofReal,Complex.conj_conj,mul_left_comm]
  simp_rw [ht]
  rw [← Finset.mul_expect,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Sharp.Select.eps_pos _).le,← Sharp.Select.eps_mul]
  exact mul_le_mul_of_nonneg_left hc (Sharp.Select.eps_pos _).le

theorem scale_visit [NeZero p] (l : ℕ) (he : ∀ x, D (G.orbit a x) = g x)
    (hv : ∀ (x : ZMod N) (z : Low p), D (visit G a b c x z) = (gate z : ℂ) * g (x+shift z))
    (x : ZMod N) (z : Low p) :
    scaleRead l D (visit G a b c x z) =
      (gate z : ℂ) * scaleRead l D (G.orbit a (x + (shift z : ZMod N))) := by
  rw [scaleRead,scaleRead,hv,he,map_mul,Complex.conj_ofReal,mul_left_comm]

#print axioms scale_pairing
#print axioms scale_visit

end Cyclic.Orders.Joint.Rebase
end
