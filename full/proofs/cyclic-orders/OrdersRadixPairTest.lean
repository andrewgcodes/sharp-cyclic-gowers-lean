import OrdersRadixGridMoment

/-! For two low coordinates the sixteenth power of the
support density suffices. The proof uses only the true
separately Freiman identities inside the support. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
variable [NeZero p] [NeZero P] {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}


def test (D : Low p → Prop) (β : Low p → ZMod P) := pack (markedPhase D β)

lemma test_apply (D : Low p → Prop) (β : Low p → ZMod P) (z : Low p) (v : ZMod P) :
    test D β (packing p P (z,v)) = if D z then chi (β z) v else 0 :=
  pack_apply _ _

lemma test_disk (D : Low p → Prop) (β : Low p → ZMod P) : Bdd (test D β) :=
  fun x => marked_disk D β ((packing p P).symm x)

theorem test_four (hn : ∀ z, D z → Narrow z)
    (hb : Return.Product.Freiman (G:=fun _ : Fin 2 => ZMod p) D β) :
    (pr D)^16 ≤ U 4 (test D β) := by
  have hs (t : Low p × ZMod P) (ht : markedPhase D β t ≠ 0) : Narrow t.1 := by
    apply hn
    by_contra hh
    exact ht (by simp [markedPhase,hh])
  rw [test,pack_norm hs]
  exact grid_norm (G:=fun _ : Fin 2 => ZMod p) (by decide) hb

theorem test_dyadic {a : ℕ} (hn : ∀ z, D z → Narrow z)
    (hb : Return.Product.Freiman (G:=fun _ : Fin 2 => ZMod p) D β)
    (hd : eps a ≤ pr D) : eps (16*a) ≤ U 4 (test D β) := by
  rw [Nat.mul_comm 16,← Sharp.Select.eps_pow]
  exact (pow_le_pow_left₀ (Sharp.Select.eps_pos _).le hd 16).trans (test_four hn hb)

#print axioms test_apply
#print axioms test_disk
#print axioms test_four
#print axioms test_dyadic

end Cyclic.Orders.Joint.Radix
end
