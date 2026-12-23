import OrdersPartnersTransferAll

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Gowers
open scoped Classical BigOperators
set_option autoImplicit false

variable {N s P C : ℕ} [NeZero N] {δ : ℝ}
  {T : (n : ℕ) → (ZMod n → ℂ) → Prop}

/-- Converting a prime correlation exponent into the all-period one
costs only a constant factor, independent of the order of the norm. -/
lemma transfer_rate (hδ : 0 < δ) (hd : δ ≤ 1) (hC : 1 ≤ C) :
    (δ/2)^(12*C) ≤ min (δ/16) ((δ/2048/2)^C) := by
  have ht : (δ/2)^12 ≤ δ/2048/2 := by
    rw [div_pow]
    have hp := pow_le_of_le_one hδ.le hd (by decide : (12:ℕ) ≠ 0)
    linarith
  have h := pow_le_pow_left₀ (by positivity) ht C
  rw [pow_mul]
  apply le_min _ h
  refine h.trans ?_
  have hp := pow_le_of_le_one (show 0 ≤ δ/2048/2 by positivity)
    (show δ/2048/2 ≤ 1 by linarith) (show C ≠ 0 by omega)
  linarith

theorem transfer_polynomial (hs : 2 ≤ s) (hδ : 0 < δ) (hC : 1 ≤ C)
    (hprime : PrimeBound s T P (δ/2048) ((δ/2048/2)^C))
    (R : (ZMod N → ℂ) → Prop) (hsmall : N < 16 → ∀ a : ZMod N, R (chi a))
    (hpull : ∀ p : ℕ, Nat.Prime p → P ≤ p → 8*N ≤ p →
      ∀ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g → (∀ x, ‖g x‖ ≤ 1) → R (pullTest t m.val g))
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U s f) :
    ∃ g, R g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ (δ/2)^(12*C) ≤ corr f g := by
  obtain ⟨g,hg,hb,hc⟩ := transfer hs hprime R hsmall hpull hf hu
  exact ⟨g,hg,hb,(transfer_rate hδ (hu.trans (U_one_bound _ hf)) hC).trans hc⟩

#print axioms transfer_polynomial

end Cyclic.Orders.Nil
end
