import OrdersHistoricalSetup

/-! Anchor the measured value by killing the full reference
section on the live list. The success fibre is still fixed
independently of the later choice of seed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Cyclic.Orders.Joint.Dilation (Seed mult Covers)
variable {V J L : Type} [AddCommGroup V] [Module ℝ V] [Fintype J] [Fintype L]
  {p n k b d r s n' d' r' s' m : ℕ} [Fact (Nat.Prime p)]

set_option maxHeartbeats 800000 in
theorem measured_response {S : J → ZMod p → Prop} (hS : ∀ j, eps k ≤ pr (S j))
    (hp : 2^(k+1) ≤ p) (a a₀ : ZMod p)
    {A B : ZMod p × ZMod p → Prop} {q q' : ZMod p → ZMod p → L → V}
    (M : Plane p r s d n A q) (N : Plane p r' s' d' n' B q')
    (x : J → ZMod p) (c : ZMod p) (w : J → ℤ) (j₀ : J)
    (hw : cost w ≤ 2^b) (hw' : ∑ j, w j = 0)
    (hs : ∀ j, w j ≠ 0 → S j a ∧ S j a₀)
    (ha : ∀ j, w j ≠ 0 → ∀ z, S j z → A (z,x j))
    (hb : ∀ j, w j ≠ 0 → ∀ z, S j z → B (z,c))
    (hy : eval (fun j => aug (M.Y (x j))) w = 0)
    (href : eval (q a₀ ∘ x) w = 0)
    {R : L → Type} [∀ i, Fintype (R i)] (Z : ∀ i, ZMod p → R i → ℝ)
    (hr : ∀ i, Fintype.card (R i) ≤ m) (hz : ∀ i, ∃ α, RegularLift (Z i) α)
    (hZ : ∀ i z, Bounded m (Z i z))
    (f : J → ZMod p → V) (g : L → J → ZMod p → V) (h : J → L → V)
    (he : ∀ j z, S j z → ∀ i, f j z - g i j z = q z (x j) i + q' z c i + h j i) :
    ∃ T : ZMod p → Prop,
      eps (ticket (k+2) n b r d n' r' d' m (Fintype.card L) (Fintype.card J)) ≤ pr T ∧
      ∀ {u l t : ℕ} [NeZero u] (σ : Seed p u l), Covers T (2^t) σ →
      ∃ (C : Correction S w a a₀ (k+2) T (mult σ.1)) (e : Dilation.Strings (2^t) l),
        C.l-C.m = Dilation.code σ.2 e ∧
        (∀ i, C.result f - C.result (g i) = eval (M.hidden a ∘ x) w i) ∧
        ∀ i t v, T t → T v → Aligned C.u (Z i) j₀ t v := by
  have h₀ : eval (fun j => q a (x j) - q a₀ (x j)) w = eval (M.hidden a ∘ x) w := by
    rw [M.projection a x w hy,eval_sub]
    change eval (q a ∘ x) w - eval (q a₀ ∘ x) w = _
    rw [href,sub_zero]
  have H := response hS hp a a₀ M N x c w j₀ hw hw' hs ha hb hy Z hr hz hZ f g h he
  rw [h₀] at H
  exact H

#print axioms measured_response
end Cyclic.Orders.Joint.Menu
end
