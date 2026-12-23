import OrdersPartnersBlocks

noncomputable section
namespace Cyclic.Orders.Nil
open Finset Gowers
open scoped Classical BigOperators
set_option autoImplicit false

variable {N s P : ℕ} [NeZero N] {δ η : ℝ} {T : (n : ℕ) → (ZMod n → ℂ) → Prop}

/-- A prime-order inverse assertion with no dependence on the ultimate
modulus. The prime threshold may depend arbitrarily on the accuracy. -/
def PrimeBound (s : ℕ) (T : (n : ℕ) → (ZMod n → ℂ) → Prop) (P : ℕ) (δ η : ℝ) : Prop :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → δ ≤ U s f → ∃ g, T p g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ η ≤ corr f g

theorem transfer_large (hs : 2 ≤ s) (hprime : PrimeBound s T P (δ/2048) η)
    (hN : 16 ≤ N) {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U s f) :
    ∃ (p : ℕ) (_ : Nat.Prime p), P ≤ p ∧ 8*N ≤ p ∧
      ∃ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ η ≤ corr f (pullTest t m.val g) := by
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (max P (8*N))
  let _ : NeZero p := ⟨hq.ne_zero⟩
  obtain ⟨hp₁,hp₂⟩ := max_le_iff.mp hp
  obtain ⟨t,ht,hl⟩ := Blocks.localize_pad (s := s) (by omega) hN hp₂ hf
  obtain ⟨g,hg,hb,hc⟩ := hprime p hq hp₁ _ ht
    ((div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2048)).trans hl)
  obtain ⟨m,hm⟩ := padding_extract hp₂ (localize f t) g
  refine ⟨p,hq,hp₁,hp₂,t,m,g,hg,hb,?_⟩
  rw [pullTest_corr]
  exact hc.trans hm

/-- The only closure hypotheses are small cyclic characters and translated
complete blocks using the fixed tent function. -/
theorem transfer (hs : 2 ≤ s) (hprime : PrimeBound s T P (δ/2048) η)
    (R : (ZMod N → ℂ) → Prop) (hsmall : N < 16 → ∀ a : ZMod N, R (chi a))
    (hpull : ∀ p : ℕ, Nat.Prime p → P ≤ p → 8*N ≤ p →
      ∀ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g → (∀ x, ‖g x‖ ≤ 1) → R (pullTest t m.val g))
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U s f) :
    ∃ g, R g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ min (δ/16) η ≤ corr f g := by
  by_cases hN : 16 ≤ N
  · obtain ⟨p,hp,hP,h8,t,m,g,hg,hb,hc⟩ := transfer_large hs hprime hN hf hu
    exact ⟨_,hpull p hp hP h8 t m g hg hb,fun x => pullTest_bound hb t x m.val,
      (min_le_right _ _).trans hc⟩
  · obtain ⟨a,ha⟩ := U_correlation hs f
    refine ⟨chi (-a),hsmall (by omega) _,fun x => (norm_chi _ x).le,
      (min_le_left _ _).trans ?_⟩
    have hn : (N:ℝ) ≤ 16 := by exact_mod_cast (show N ≤ 16 by omega)
    have he : δ/16 ≤ U s f / N :=
      (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 16)).trans
        (div_le_div_of_nonneg_left (U_nonneg s f) (Nat.cast_pos.mpr (NeZero.pos N)) hn)
    simpa only [corr,chi_neg_left,hat] using he.trans ha

/-- A power threshold suffices, with the same extracted correlation. -/
theorem transfer_pow (hs : 2 ≤ s) (hδ : 0 < δ)
    (hprime : PrimeBound s T P ((δ/2)^12) η)
    (R : (ZMod N → ℂ) → Prop) (hsmall : N < 16 → ∀ a : ZMod N, R (chi a))
    (hpull : ∀ p : ℕ, Nat.Prime p → P ≤ p → 8*N ≤ p →
      ∀ (t : ZMod N) (m : Fin (copies N p)) (g : ZMod p → ℂ),
        T p g → (∀ x, ‖g x‖ ≤ 1) → R (pullTest t m.val g))
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ U s f) :
    ∃ g, R g ∧ (∀ x, ‖g x‖ ≤ 1) ∧ min (δ/16) η ≤ corr f g := by
  have hd : δ ≤ 1 := hu.trans (U_one_bound _ hf)
  have he : (δ/2)^12 ≤ δ/2048 := by
    rw [div_pow]
    have hp := pow_le_of_le_one hδ.le hd (by decide : (12:ℕ) ≠ 0)
    linarith
  refine transfer (T := T) (P := P) hs ?_ R hsmall hpull hf hu
  intro p _ hp hP g hg hl
  exact hprime p hp hP g hg (he.trans hl)

#print axioms transfer_large
#print axioms transfer
#print axioms transfer_pow

end Cyclic.Orders.Nil
end
