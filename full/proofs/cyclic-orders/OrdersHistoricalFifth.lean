import OrdersHistoricalReady
import OrdersResponseSource

/-! Apply the preparation theorem to the actual heavy frequency
graph, including its literal representatives and true shifts. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Gowers
open Gowers.Glue (unit)

set_option maxHeartbeats 900000 in
theorem fifth_reference (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ ∀ B : ℕ, 1 ≤ B → ∃ K N : ℕ,
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {f : ZMod p → ℝ}, unit f → eps (A*t^b) ≤ U 5 (fun x => (f x:ℂ)) →
    ∃ E' ξ, Triple (Spectrum.cost 2*(A*t^b)) f E' ξ ∧
    let D := E' ∘ toSteps p
    let F := fun z => ((ξ (toSteps p z)).val:ℝ)/p
    ∃ D₀, (∀ z, D₀ z → D z) ∧ eps (C*t^b) ≤ pr D₀ ∧ Prepared (C*t^b) (C*t^(b+1)) D₀ F ∧
    ∀ {Y : Type} [Fintype Y] {d : ℕ}, d ≤ B*(t^b)^3 →
    ∀ (μ : Law Y) (P : Y → Point (ZMod p) → Fin d → ℝ),
    ∃ (r : Y → ℕ) (U : ∀ y, Fin (r y) → ℝ)
      (E : Point (ZMod p) → Prop) (v : Fin (draws b) → Point (ZMod p))
      (R S T : Fin (draws b) → ZMod p → ZMod p → ℝ),
      (∀ y, r y ≤ K*(1+d*t)) ∧ eps (C*t^b) ≤ pr E ∧
      Nonempty (ReferenceData (C*t^b) (C*t^(b+1)) (L*t^b) E
        (fun x y j => R j x y) (fun x y j => S j x y) (fun x y j => T j x y)) ∧
      (∀ j, Decomposition E F (v j) (R j) (S j) (T j)) ∧
      (∀ a, E a → ∀ j, D₀ a ∧ D₀ (a+v j)) ∧
      ∀ a, E a → 4/5 ≤ μ.probability (fun y =>
        Included (fun j => P y (a + v j)) (U y) (B*t^b) (t^b)) := by
  have hA : 1 ≤ Spectrum.cost 2 * A := Nat.mul_pos (by unfold Spectrum.cost; positivity) ha
  obtain ⟨C,L,hC,hL,H⟩ := prepare_reference (V:=ℝ) b hb _ hA
  refine ⟨C,L,hC,hL,fun B hB => ?_⟩
  obtain ⟨K,N,H'⟩ := H B hB
  refine ⟨K,N,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H' t ht hN
  refine ⟨M,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,h⟩ := triple (Nat.mul_pos ha (Nat.one_le_pow _ _ (by omega))) hf hu
  obtain ⟨hd,hs⟩ := source h
  rw [← Nat.mul_assoc] at hd
  exact ⟨E,ξ,h,hM hp hd hs⟩

#print axioms fifth_reference
end Cyclic.Orders.Joint.Response
end
