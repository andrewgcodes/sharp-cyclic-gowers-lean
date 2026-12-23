import OrdersRadixExperiment

/-! The common experiment gives one event on which every
calibrated scale chain can be compared. The event can be
restricted after sampling without changing the comparisons. -/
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
open Rebase (time time_range)
open NearFour.Phase (bin bin_mem)
variable {n K m : ℕ}
open Return.Product (Freiman)
open Response (Point supportedPairs onPairs)
open Response.TripleSlope (companion)
open Response.Refine (shadow)
variable {D E : Point (ZMod p) → Prop} {i : Fin 3} {a v : ℕ}
variable {r : ℕ} {axis : Fin r → Fin 3} {β : Fin r → Low p → ZMod P}
variable {width : Fin r → ℕ} {q : (i : Fin r) → Low p → Fin (width i) → ℝ}
  {ε : ℝ}
open NearFour.Sweep (Seed)
variable {j : ℕ} {X : Type}
variable [NeZero p]


variable [Fact (Nat.Prime P)] {M : Measurements p P width}

theorem Ready.event (h : Ready M a n j axis q D E)
    (μ : Law (Point (ZMod p))) (hμ : ∀ x, 0 < μ.mass x → E x) :
    ∃ (z : Seed P) (S : Point (ZMod p) → Prop), 99/100 ≤ μ.probability S ∧
      (∀ x, S x → E x) ∧
      ∀ x y, S x → S y → M.names a n j axis z x = M.names a n j axis z y →
      ∀ (L : ℝ) (m : ℕ) (u v : ℝ), 0 < L → L ≤ ((2:ℝ)^n)^m → |u| ≤ L/8 → |v| ≤ L/8 →
      ∀ ι : ℕ → Requests width, reads n m axis q ι x L u → reads n m axis q ι y L v →
      (∀ i ≤ m, M.close a n j axis z x y (ι i)) → |u-v| < 1/(100*(2:ℝ)^n) := by
  obtain ⟨z,hz⟩ := h.2.2.2 μ hμ
  refine ⟨z,fun x => E x ∧ M.good a n j axis z x,hz.trans ?_,fun _ hx => hx.1,?_⟩
  · apply μ.avg_mono
    intro x hx
    simp only [hμ x hx,true_and,le_refl]
  intro x y hx hy he L m u v hL hm hu hv ι h₁ h₂ hc
  exact h.2.2.1.recover hx.2 hy.2 he hL hm hu hv ι h₁ h₂ hc

#print axioms Ready.event

end Cyclic.Orders.Joint.Radix
end
