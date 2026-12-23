import OrdersSpreadChain

/-! Specialize to the three cyclic factors. The pure
ordered errors have been removed, and a common scalar multiplier
can be absorbed into the real sets before this step. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



lemma relative {A : ℝ → Prop} (h : Cost n J A) (W : Fin d → ℝ) (e : ℕ) :
    Gain.Relative n J e W A := by
  obtain ⟨T,hT,hA⟩ := h
  exact ⟨T,hT,fun x hx => ⟨x,hA x hx,by rw [sub_self];exact IBox.zero _ _⟩⟩

theorem tables (h : Captures 3 N C) (hN : N ≤ n) (hn : 2 ≤ n) :
    Gain.Tables (C*3^4) n := by
  intro l hl d hd A q P hA hq
  have h₁ : n ≤ 3*n := by omega
  obtain ⟨E,hE,hμ⟩ := h (hN.trans h₁) (hn.trans h₁)
    (hl.trans (Nat.pow_le_pow_left h₁ _)) (hd.trans (Nat.pow_le_pow_left h₁ _)) h₁ P A q
    ((eps_le (show n+4 ≤ 3*n by omega)).trans hA) (Total.hereditary A q P hq)
  refine ⟨fun x => A x ∧ E (q x),1,E,fun _ hx => hx.1,?_,le_rfl,
    fun _ hx => by rw [one_smul]; exact hx.2,?_⟩
  · rw [← mul_assoc] at hμ
    exact (eps_le (Nat.mul_le_mul_right n (Nat.mul_le_mul_left C (by decide)))).trans hμ
  apply relative
  exact hE.mono h₁ (le_of_eq (by ring))

theorem of_compact (h :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ c : ℕ, 1 ≤ c ∧ Compact j N c) :
    ∃ C : ℕ, ∀ n ≥ max N 2, Gain.Tables C n := by
  obtain ⟨c₁,h₁,g₁⟩ := h 1 (by decide) (by decide)
  obtain ⟨c₂,h₂,g₂⟩ := h 2 (by decide) (by decide)
  obtain ⟨c₃,h₃,g₃⟩ := h 3 (by decide) (by decide)
  obtain ⟨_,_,a⟩ := step (zero N) h₁ g₁
  obtain ⟨_,_,b⟩ := step a h₂ g₂
  obtain ⟨C,_,c⟩ := step b h₃ g₃
  exact ⟨C*3^4,fun _ ht => tables c (le_of_max_le_left ht) (le_of_max_le_right ht)⟩

#print axioms tables
#print axioms of_compact
end Cyclic.Orders.Joint.Spread
end
