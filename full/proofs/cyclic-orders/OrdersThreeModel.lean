import OrdersThreeMetric

/-! Realize the simultaneous Heisenberg coordinates
at step two. The powers, lattice returns and normalized
decoder are transported without changing the signal. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}


def current (d : ℕ) : Model (3*d) :=
  Legacy.model (s:=3) (H.model d) (Legacy.heisenberg_step d)

lemma current_pow (g : H d) (n : ℕ) :
    (current d).pow g.pack n = (g^n).pack := by
  rw [current,legacy_pow,H.pack_pow]

lemma current_linear {N : ℕ} {g : H d} (hg : g.Linear N) :
    (current d).Linear N g.pack := by
  rw [Nil.Model.Linear,current_pow,H.integral_pack]
  exact hg

lemma current_decoder {A L : ℝ} {F : H d → ℂ} (hL : 0 ≤ L) (h : H.Decoder A L F) :
    (current d).Decoder A L (fun x => F (H.read x)) :=
  legacy_decoder (H.model d) (Legacy.heisenberg_step d) hL (Legacy.heisenberg_decoder h)

lemma read_comm (x y : Vec (3*d)) :
    H.read ((current d).comm x y) = (H.read x * H.read y) * (H.read y * H.read x)⁻¹ := by
  rw [Nil.Model.comm,current,legacy_inv]
  change H.read ((H.model d).mul ((H.model d).mul x y)
    ((H.model d).inv ((H.model d).mul y x))) = _
  rw [H.read_mul,H.read_mul,H.read_inv,H.read_mul]

#print axioms current_pow
#print axioms current_linear
#print axioms current_decoder
#print axioms read_comm

end Cyclic.Orders.Joint.Three
end
