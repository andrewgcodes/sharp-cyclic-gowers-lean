import OrdersTripleSlopeLaw

/-! Fit the three directions in sequence and rescale every
slope and every intercept to one positive integer. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Return.Anchored.Plan.Packet (point)
open scoped Classical BigOperators
set_option autoImplicit false
namespace TripleSlope
variable {p d n m v a b c : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
  {π : E →+ G} {x u : ZMod p → Coeff d} {D : Point (ZMod p) → Prop}
  {f : Point (ZMod p) → G}


variable [NeZero p]

set_option maxHeartbeats 1200000 in
theorem common (h₀ : Fit π a m v x u f D 0)
    (h₁ : Fit π b m (12307*a) x u f D 1) (h₂ : Fit π c m (12307*b) x u f D 2)
    (hp : eps v ≤ pr D) :
    let l := 12305*a + 12305*b + 12305*c
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^l ∧
    ∃ S, (∀ z, S z → D z) ∧ eps (12307*c) ≤ pr S ∧
      ∀ i, Law π (l+m) x u (fun z => q • f z) S i := by
  intro l
  obtain ⟨i,hi,hi',D₁,hD₁,hμ₁,hA⟩ := h₀ D (fun _ => id) hp
  obtain ⟨j,hj,hj',D₂,hD₂,hμ₂,hB⟩ := h₁ D₁ hD₁ hμ₁
  have hD (z) (hz : D₂ z) := hD₁ z (hD₂ z hz)
  obtain ⟨k,hk,hk',S,hS,hμ₃,hC⟩ := h₂ D₂ hD hμ₂
  have htot : i*j*k ≤ 2^l := by
    rw [show l = 12305*a+12305*b+12305*c from rfl,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hi' hj') hk'
  refine ⟨i*j*k,Nat.mul_pos (Nat.mul_pos hi hj) hk,htot,S,fun z hz => hD z (hS z hz),hμ₃,?_⟩
  intro t
  fin_cases t
  · have he : i*j*k = j*k*i := by ring
    rw [he]
    simp only [mul_smul (j*k)]
    exact hA.mono (fun z hz => hD₂ z (hS z hz))
      ((Nat.le_mul_of_pos_right _ hi).trans (he ▸ htot : j*k*i ≤ 2^l)) le_rfl
  · have he : i*j*k = i*k*j := by ring
    rw [he]
    simp only [mul_smul (i*k)]
    exact hB.mono hS ((Nat.le_mul_of_pos_right _ hj).trans (he ▸ htot : i*k*j ≤ 2^l)) le_rfl
  simp only [mul_smul (i*j)]
  exact hC.mono (fun _ => id) ((Nat.le_mul_of_pos_right _ hk).trans htot) le_rfl

#print axioms common
end TripleSlope
end Cyclic.Orders.Joint.Response
end
