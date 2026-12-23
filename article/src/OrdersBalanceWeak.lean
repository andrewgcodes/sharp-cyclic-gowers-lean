import OrdersBalanceUpgrade
import GowersCS

/-! A positive correlation with one of finitely many arbitrary-dimensional
tests suffices. No rate of correlation as a function of the threshold is
assumed. Only prime periods beyond a fixed threshold are tested. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Regular
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {k : ℕ}

def Weak (s : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ (η : ℝ) (S : Finset (Entry s)) (P : ℕ), 0 < η ∧
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ f : ZMod p → ℂ,
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ A ∈ S, ∃ g : Cycle A.model p, η ≤ ‖correlation f (A.term g)‖

def Boost (δ ρ : ℝ) (T : Finset (Entry k)) (P : ℕ) :=
  ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ (f s : ZMod p → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → (∀ x, ‖s x‖ ≤ 1) →
    δ ≤ Gowers.U k f → Gowers.U k s < δ/2 → Improve T f s ρ

theorem boost (hw : Weak k) {δ η : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (he : 0 < η) :
    ∃ (ρ : ℝ) (T : Finset (Entry k)) (P : ℕ), 0 < ρ ∧ ρ ≤ η ∧ Boost δ ρ T P := by
  obtain ⟨b,T,P,hb,hT⟩ := hw (δ/4) (by positivity) (by linarith)
  refine ⟨min b η,T,P,by positivity,min_le_right _ _,?_⟩
  intro p _ hp ht f s hf hs h hsmall
  let r := fun x => (2:ℂ)⁻¹ * (f-s) x
  have hr (x) : ‖r x‖ ≤ 1 := by
    simp only [r,norm_mul,norm_inv,Complex.norm_ofNat,Pi.sub_apply]
    linarith [norm_sub_le (f x) (s x),hf x,hs x]
  have hl : δ/4 ≤ Gowers.U k r := by
    have hh := Gowers.U_add_le k (f-s) s
    rw [show (fun x => (f-s) x + s x) = f by ext x; simp] at hh
    unfold r
    rw [Gowers.U_const_mul,norm_inv,Complex.norm_ofNat]
    linarith
  obtain ⟨B,hB,u,hc⟩ := hT p hp ht r hr hl
  have hmul : correlation r (B.term u) = (2:ℂ)⁻¹ * correlation (f-s) (B.term u) := by
    simp only [correlation,r,mul_assoc,mul_expect]
  rw [hmul,norm_mul,norm_inv,Complex.norm_ofNat] at hc
  exact ⟨B,hB,u,(min_le_left _ _).trans (by linarith)⟩

#print axioms boost
end Cyclic.Orders.Nil.Balance
end
