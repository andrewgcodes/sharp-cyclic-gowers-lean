import OrdersCoefficientsRelativePacket
import OrdersReturnRelativeLift

/-! Standard integer representatives of all centres use one common
generator list, including the period. Only the tested quadruples
need a short word representing their discrepancy. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n d : ℕ} [NeZero p]
variable {f : ZMod p → ℂ} {P : Finset (ZMod p)} {U : Fin d → ZMod p}
  {D : ZMod p × ZMod p → Prop} {ξ : ZMod p × ZMod p → ZMod p}

theorem Hereditary.integer {k : ℕ} (h : Hereditary n D ξ (InBox U k))
    (hk : 2 ≤ k) (hd : d ≤ 2^k) :
    Hereditary n D (fun z => ((ξ z).val:ℤ)) (Denom.Exact.IBox (4*k) (generators U)) :=
  h.map (fun a => (a.val:ℤ)) (fun _ _ _ _ he => lift_four hk hd he)

theorem integer_heredity (hn : 2 ≤ n) (hd : d ≤ 2^n) (hf : Bdd f)
    (hP : ∀ h ∈ P, InBox U n h)
    (h : ∀ z, D z → eps n ≤ ∑ a ∈ P, ‖hat (delta z.1 (delta z.2 f)) (ξ z+a)‖^2) :
    Hereditary n D (fun z => ((ξ z).val:ℤ)) (Denom.Exact.IBox (100*n) (generators U)) := by
  rw [show 100*n = 4*(25*n) by omega]
  exact (packet_heredity hn hd hf hP h).integer (by omega)
    (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))

#print axioms integer_heredity
end Cyclic.Orders.Relative
end
