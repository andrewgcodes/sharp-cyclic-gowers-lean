import OrdersClockFitDefect

/-! When a function has few defect centers and stays
within one translate of the error progression on a popular set,
it stays near a small list of centers everywhere. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)



theorem extend (h : Walks.Palette n (boxBalls e W) f)
    {S : ZMod m → Prop} (hp : eps b ≤ pr S) {c : ℝ}
    (hs : ∀ x, S x → IBox k W (f x - c)) :
    ∃ T : ZMod m → ℝ, Small (b+1+n+n) T ∧
      ∀ x, IBox (max (n+1+e) (k+1) + 1) W (f x - T x) := by
  obtain ⟨g,i,hi⟩ := Walks.restore h hp
  refine ⟨g ∘ i,?_,?_⟩
  · have ht : Small (b+1+n+n) g := by
      apply card_image_le.trans
      rw [card_univ,Fintype.card_fin]
    exact pull ht i
  intro x
  obtain ⟨a,u,ha,hu,hx⟩ := hi x
  have h₀ : n+n ≤ 2^(n+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have h₁ := Walks.from_radius hx h₀
  have h₂ := box_sub (hs a ha) (hs u hu)
  rw [sub_sub_sub_cancel_right] at h₂
  have hh := box_add (h₁.mono (le_max_left _ (k+1))) (h₂.mono (le_max_right (n+1+e) _))
  rw [sub_add_cancel] at hh
  exact hh

#print axioms extend
end Cyclic.Orders.Joint.Digits
end
