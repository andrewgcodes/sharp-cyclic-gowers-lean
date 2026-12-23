import OrdersCrossingPublic
import ControlPeriodChar

/-! Filter a disk along a progression using a field-valued
modulation parameter. Each multiplier depends only on the
value of one affine form in the two random parameters. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
variable {T : ℕ}


def window (T : ℕ) (q : ZMod p) := 𝔼 a : Fin T, chi q (a.val:ZMod p)

def isolate (T : ℕ) (r n y : ZMod p) :=
  𝔼 a : Fin T, f (y+a.val*r) * conj (chi n (a.val:ZMod p))

lemma isolate_bdd (hf : Bdd f) [NeZero T] (r n : ZMod p) :
    Bdd (isolate f T r n) := by
  intro y
  unfold isolate
  refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le univ_nonempty ?_)
  intro a _
  rw [norm_mul,Complex.norm_conj,norm_chi,mul_one]
  exact hf _

lemma translate_hat (j d : ZMod p) :
    (𝔼 y, f (y+d) * conj (chi j y)) = hat f j * chi j d := by
  rw [hat,expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight d) _ _ fun y => ?_
  change _ = f (y+d) * conj (chi j (y+d)) * chi j d
  rw [chi_add,map_mul,mul_assoc,mul_assoc,mul_comm (conj (chi j d)),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one,mul_one]

lemma window_factor (j r n a : ZMod p) :
    chi j (a*r) * conj (chi n a) = chi (j*r-n) a := by
  unfold chi
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
    mul_assoc j r a,mul_comm r a]

theorem isolate_hat (T : ℕ) (j r n : ZMod p) :
    hat (isolate f T r n) j = hat f j * window T (j*r-n) := by
  conv_lhs => simp only [hat,isolate,expect_mul]
  rw [expect_comm,window,mul_expect]
  refine expect_congr rfl fun a _ => ?_
  change (𝔼 y, f (y+a.val*r) * conj (chi n a.val) * conj (chi j y)) =
    hat f j * chi (j*r-n) a.val
  rw [← window_factor,← mul_assoc,← translate_hat,expect_mul]
  exact expect_congr rfl fun _ _ => mul_right_comm _ _ _

#print axioms isolate_bdd
#print axioms translate_hat
#print axioms window_factor
#print axioms isolate_hat

end Cyclic.Orders.Joint.Crossing
end
