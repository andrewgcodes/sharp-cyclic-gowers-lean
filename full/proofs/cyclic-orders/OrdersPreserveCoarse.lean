import OrdersPreservePlane

/-! For an already peeled direction use the zero slope
comparison. Its multiplier does not see the scale of the
metric errors. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

theorem previous (hz : Lifts n Z) (hC : (laterBase w)^7 ≤ C)
    (hw : 2*(v+4*n)+3 ≤ w)
    (h₀ : Row π m P f A.fine A.coarse F U)
    (h₁ : Coarse π m (swapSet P) A.coarse (Function.swap f))
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    Fit π P f F A True w v m := by
  have hp' : enlarge v n ^ 7 ≤ C := by
    refine le_trans (Nat.pow_le_pow_left ?_ 7) hC
    unfold enlarge enlargeCost laterBase
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q,hq,hq',g,T,ht,hμ,he⟩ := Joint.Scale.remainder A hz hp' hp hs h₀ h₁ hl
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 4*(2*v+1)+m+6 ≤ 2000000*w+m+100)).trans hL)
  have hd := hq'.trans (Nat.pow_le_pow_right (by decide)
    (show 3*(2*v+1) ≤ den w by unfold den;omega))
  refine ⟨q,hq,hd,T,ht,(eps_le (by unfold retained;omega)).trans hμ,?_⟩
  rw [transverse,if_pos trivial]
  intro t s s' h h' hu
  have H := Rectify.sub (he s t h) (he s' t h')
  rw [hu,sub_sub_sub_cancel_right] at H
  refine H.mono ?_
  rw [← mul_two,← pow_succ]
  unfold errorCost secondCost den err residualCost enlargeCost
  exact pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxHeartbeats 2600000 in
theorem move (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+4*n)+3 ≤ w)
    (h₀ : Row π m P f A.fine A.coarse F U)
    (h₁ : transverse π m P f A frozen) (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    Fit π P f F A frozen w v m := by
  unfold transverse at h₁
  by_cases h : frozen
  · rw [if_pos h] at h₁
    rw [propext (iff_true_intro h)]
    exact previous A hz hC hw h₀ h₁ hp hs hl hL
  rw [if_neg h] at h₁
  obtain ⟨Y',V',hy⟩ := h₁
  rw [propext (iff_false_intro h)]
  exact fresh A hz hst hC hw h₀ hy hp hdiv hl hL

#print axioms previous
#print axioms move
end Cyclic.Orders.Joint.Preserve
end
