import OrdersPromoteNearFourWeight
import OrdersPromoteNearFourNormalize
import OrdersPromoteNearFourRestrict

/-! Deterministic Lipschitz stability for matched candidate lists.
No accuracy event is assumed. Only the common bit bound and the
inverse correlation threshold enter the Lipschitz constant. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset Stability
open scoped Classical
set_option autoImplicit false
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Nonempty S]
  {m : ℕ} {η R δ ε : ℝ} {g g' : S → ℝ}

theorem update_aligned {y y' : I → ℝ} {φ φ' : I → S → ℂ} {out out' : I → ℂ}
    (hi : Fintype.card I ≤ 2^m) (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R)
    (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hm : ∀ i, |y i - y' i| ≤ δ ∧ (∀ l, ‖φ i l - φ' i l‖ ≤ δ) ∧ ‖out i - out' i‖ ≤ δ)
    (hg : ∀ l, |g l| ≤ 1) (hf' : ∀ i l, ‖φ' i l‖ ≤ 1)
    (ho : ∀ i, ‖out i‖ ≤ 1) (ho' : ∀ i, ‖out' i‖ ≤ 1)
    (hc : ∀ l, |g l - g' l| ≤ ε) :
    |update m η R y g φ out - update m η R y' g' φ' out'| ≤ sensitivity m η * (δ+ε) := by
  let r := B m η * (2*(δ+ε))
  have hr : 0 ≤ r := mul_nonneg (B_pos m hη).le (by positivity)
  have hsc i := score_change hg (hf' i) (hm i).2.1 hc
  have h₁ := weights_change hi hη hu hR hd he (r := r) rfl
    (fun i => (hm i).1) (fun i => (hm i).2.1) hsc
  have h₂ := weights_change hi hη hu hR hd he (r := r) rfl
    (y := y') (y' := y) (φ := φ') (φ' := φ) (g := g') (g' := g)
    (fun i => by rw [abs_sub_comm]; exact (hm i).1)
    (fun i l => by rw [norm_sub_rev]; exact (hm i).2.1 l)
    (fun i => by rw [abs_sub_comm]; exact hsc i)
  have hw := weights_nonneg m η R y g φ
  have hw' := weights_nonneg m η R y' g' φ'
  have hv := variation hw hw' (by positivity) (τ_pos m).le (tail_card hi) h₁ h₂
  exact (normalized_sum hw hw' ho (combine_bound hw ho) (combine_bound hw' ho') hd
    (fun i => (hm i).2.2) hv).trans (rate m hη hu hd he rfl)

theorem update_stable {y : I → ℝ} {y' : J → ℝ}
    {φ : I → S → ℂ} {φ' : J → S → ℂ} {out : I → ℂ} {out' : J → ℂ}
    (hi : Fintype.card I ≤ 2^m) (hη : 0 < η) (hu : η ≤ 1) (hR : 1 ≤ R)
    (hd : 0 ≤ δ) (he : 0 ≤ ε) (hm : Matching R δ y y' φ φ' out out')
    (hg : ∀ l, |g l| ≤ 1) (hf' : ∀ i l, ‖φ' i l‖ ≤ 1)
    (ho : ∀ i, ‖out i‖ ≤ 1) (ho' : ∀ i, ‖out' i‖ ≤ 1)
    (hc : ∀ l, |g l - g' l| ≤ ε) :
    |update m η R y g φ out - update m η R y' g' φ' out'| ≤ sensitivity m η * (δ+ε) := by
  obtain ⟨s,e,h₁,h₂,ha⟩ := hm.reduce hR m η g g'
  rw [h₁,h₂]
  have hs : Fintype.card s ≤ 2^m := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans hi
  exact update_aligned hs hη hu hR hd he ha hg (fun i => hf' (e i))
    (fun i => ho i) (fun i => ho' (e i)) hc

#print Matching
#print sensitivity
#check update_stable
#print axioms update_aligned
#print axioms update_stable
end Cyclic.Orders.NearFour.Selector
end
