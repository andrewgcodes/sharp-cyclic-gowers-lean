import OrdersReturnVariableFinish

/-! Normalize the input alphabet at a fixed parameter. This step keeps
one common exceptional set for all the coefficients. -/
noncomputable section
namespace Cyclic.Orders.Agreement.RowReturn
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j d L n m r a b : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

open Propagate

lemma input_ge (L : ℕ) : L ≤ input L := by unfold input; omega

theorem step [Fintype H] {c C : ℕ} (hc : 1 ≤ c) (hcC : c ≤ C)
    (hL : 2 ≤ L) (hN : amount k L ((input L)^c) ≤ L^C)
    (hη : 0 ≤ η) (hu : η < 1) {g : H → ℝ}
    (hlaws : ∀ (S : Finset (H → ℝ)), S.card ≤ 2^input L →
      (∀ h ∈ S, NP j (input L) h) → ∀ F : Params k H → Word k → H → ℝ,
      (∀ t w, F t w ∈ S) →
      pr (fun t => ¬alt (fun w => g (slot w t)) = ∑ w, F t w (slot w t)) ≤ η →
      MetricLaws (npBalls H (j-1) ((input L)^c)) ((input L)^c) (moment F) j (c*η))
    (h : MixedExpansion k j L η g) :
    ReducedExpansion k j (L^C) (C*η) g := by
  obtain ⟨d,hd,P,hP,S,hs,hl,hgood⟩ := h
  obtain ⟨z,f,hz,hf,ha⟩ := assign hu hgood
  have hcount : count L ≤ input L := Nat.le_add_right _ _
  have hb := (catalog_card hd hs (read P)).trans (Nat.pow_le_pow_right (by decide) hcount)
  have hm := hlaws _ hb (catalog_np hd hP hl) (combined P z f)
    (fun t w => listed (hz t w) (hf t w)) ha
  have he : (c:ℝ)*η ≤ C*η := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcC) hη
  have ht : η ≤ C*η := le_mul_of_one_le_left hη (by exact_mod_cast hc.trans hcC)
  exact finish hL hd ((input_ge L).trans (le_pow hc)) hN hP hs hl hz hf
    (ha.trans ht) ⟨fun i => (hm.split i).trans he,fun σ => (hm.perm σ).trans he⟩

theorem of_laws (k j a b : ℕ)
    (h : ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ {η : ℝ}, eps L ≤ η → ∀ (S : Finset (Domain p a b → ℝ)), S.card ≤ 2^L →
      (∀ f ∈ S, NP j L f) → ∀ (g : Domain p a b → ℝ)
      (F : Params k (Domain p a b) → Word k → Domain p a b → ℝ), (∀ t w, F t w ∈ S) →
      pr (fun t => ¬alt (fun w => g (slot w t)) = ∑ w, F t w (slot w t)) ≤ η →
      MetricLaws (npBalls (Domain p a b) (j-1) (L^c)) (L^c) (moment F) j (c*η)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ {η : ℝ}, eps L ≤ η → C*η ≤ 1 →
      ∀ g : Domain p a b → ℝ, MixedExpansion k j L η g → ReducedExpansion k j (L^C) (C*η) g := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨u,_,hb⟩ := amount_rate k c
  let C := c+u+2
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,by omega,?_⟩
  intro L hL
  obtain ⟨R,hR⟩ := hh (input L) (hL.trans (input_ge _))
  refine ⟨R,?_⟩
  intro p _ hp η hη ht g hg
  have he := (eps_pos _).le.trans hη
  have hs : η < 1 := by
    have hx : (2:ℝ)*η ≤ C*η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hC) he
    linarith
  have hb' := (hb L hL).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega : u ≤ C))
  exact step hc (by unfold C; omega : c ≤ C) hL hb' he hs
    (fun S hS hF => hR hp ((eps_le (input_ge _)).trans hη) S hS hF g) hg

#print axioms step
#print axioms of_laws
end Cyclic.Orders.Agreement.RowReturn
end
