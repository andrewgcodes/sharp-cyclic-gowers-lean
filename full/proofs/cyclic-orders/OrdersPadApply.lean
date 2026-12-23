import OrdersPadModel

/-! The lifting horizon is linear in the digit bits when
the growth exponents have suitably bounded logarithms. -/
noncomputable section
namespace Cyclic.Orders.Joint.Padded
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E]
  {S : Finset (I → ℤ)} {m q J k n s b : ℕ} {A : I → E} {F : I → ℝ}

variable {N R : ℕ}

lemma length_le (hN : 2 ≤ N) (hk : k ≤ N) (hb : b ≤ N) :
    5*N + Slide.threshold k N + b ≤ 320*N := by
  unfold Slide.threshold Gate.cost₀ Gate.step Test.horizon
  omega

theorem Grid.model (L : E →+ Z m) (hL : Function.Injective L)
    (h : Grid A S b q J) (hN : 2 ≤ N) (hk : k ≤ N)
    (ha : Gate.loss k ≤ 8*N) (hJ : J+2 ≤ 2^k)
    (hb : b ≤ N) (hq : 320*N ≤ q) (hR : R ≤ 2^k) (hj : J ≤ N*R)
    (hc : ∃ T : Finset ℝ, T.card ≤ 2^J ∧ ∀ w : I → ℤ, cost w ≤ 2^q →
      eval A w = 0 → eval F w ∈ T) :
    Nonempty (Model A F N (2*R)) := by
  let _ := h.nonempty
  have ht := (length_le hN hk hb).trans hq
  have h₀ := Grid.sparse L hL h (show Slide.threshold k N+b ≤ q by omega)
  have h₁ := Grid.covered L hL h ht (a:=N*R) (F:=F) (by
    obtain ⟨T,hT,he⟩ := hc
    exact ⟨T,hT.trans (Nat.pow_le_pow_right (by decide) hj),he⟩)
  obtain ⟨d,D,hd,hD,hD',h₂⟩ := Slide.rechart h₀ (o:=none) (by simp) (by simp)
    hJ hk le_rfl hN ha hR h₁
  have h₃ : d ≤ 2*R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N by omega)
    exact hd.trans ((Nat.add_le_add_left hj _).trans_eq (by ring))
  exact restrict L S h₃ hD hD' h₂

#print axioms Grid.model
end Cyclic.Orders.Joint.Padded
end
