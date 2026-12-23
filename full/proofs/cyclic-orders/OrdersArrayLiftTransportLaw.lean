import OrdersArrayLiftModelLaw

/-! The map into sorted coefficient coordinates is
multiplicative and both preserves and detects membership of
the lattice. Thus it preserves the original right coset relation. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}


structure Transport {e : ℕ} (G : Model d) (H : Model e) (φ : Vec d → Vec e) : Prop where
  zero : φ 0 = 0
  mul : ∀ x y, φ (G.mul x y) = H.mul (φ x) (φ y)
  integral : ∀ x, Nil.integral (φ x) ↔ Nil.integral x

variable {e : ℕ} {H : Model e} {φ : Vec d → Vec e}

theorem Transport.pow (h : Transport G H φ) (x : Vec d) (k : ℕ) :
    φ (G.pow x k) = H.pow (φ x) k := by
  induction k with
  | zero => rw [Model.pow_zero,Model.pow_zero,h.zero]
  | succ k ih => rw [Model.pow_succ,Model.pow_succ,h.mul,ih]

theorem Transport.linear_iff (h : Transport G H φ) (x : Vec d) (k : ℕ) :
    H.Linear k (φ x) ↔ G.Linear k x := by
  rw [Model.Linear,Model.Linear,← h.pow,h.integral]

theorem Transport.orbit [NeZero n] (h : Transport G H φ) (x : Vec d) (u : ZMod n) :
    φ (G.orbit x u) = H.orbit (φ x) u :=
  h.pow x u.val

theorem Transport.inv (h : Transport G H φ) (x : Vec d) :
    φ (G.inv x) = H.inv (φ x) := by
  rw [← H.inv_mul_cancel (φ x) (φ (G.inv x)),← h.mul,G.mul_inv,h.zero,H.mul_zero]

theorem Transport.coset (h : Transport G H φ) (x y : Vec d) :
    H.EquivMod (φ x) (φ y) ↔ G.EquivMod x y := by
  rw [Model.EquivMod,Model.EquivMod,← h.inv,← h.mul,h.integral]

theorem conjugate_transport (h : Closed G m) (hl : IntegerLaw G)
    (hi : Filtered G.w 0 I) (hz : IntegerFamily I) :
    Transport G (raw G m h).model (conjugateMap h hi) :=
  ⟨conjugate_zero h hi,conjugate_mul h hi,conjugate_integral h hl hi hz⟩

#print axioms Transport.pow
#print axioms Transport.linear_iff
#print axioms Transport.orbit
#print axioms Transport.inv
#print axioms Transport.coset
#print axioms conjugate_transport

end Cyclic.Orders.Joint.ArrayLift
end
