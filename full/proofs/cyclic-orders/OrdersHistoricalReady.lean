import OrdersHistoricalMeasured

/-! Joint preselection on the input graph. All ordinary,
reference and sampling costs are chosen before the bound on
the private menus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 800000 in
theorem prepare_reference (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C L : ℕ, 1 ≤ C ∧ 1 ≤ L ∧ ∀ B : ℕ, 1 ≤ B → ∃ K N : ℕ,
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V},
      eps (A*t^b) ≤ pr D → Separate3 D F →
    ∃ D₀, (∀ z, D₀ z → D z) ∧ eps (C*t^b) ≤ pr D₀ ∧ Prepared (C*t^b) (C*t^(b+1)) D₀ F ∧
    ∀ {Y : Type} [Fintype Y] {d : ℕ}, d ≤ B*(t^b)^3 →
    ∀ (μ : Law Y) (P : Y → Point (ZMod p) → Fin d → V),
    ∃ (r : Y → ℕ) (U : ∀ y, Fin (r y) → V)
      (E : Point (ZMod p) → Prop) (v : Fin (draws b) → Point (ZMod p))
      (R S T : Fin (draws b) → ZMod p → ZMod p → V),
      (∀ y, r y ≤ K*(1+d*t)) ∧ eps (C*t^b) ≤ pr E ∧
      Nonempty (ReferenceData (C*t^b) (C*t^(b+1)) (L*t^b) E
        (fun x y j => R j x y) (fun x y j => S j x y) (fun x y j => T j x y)) ∧
      (∀ j, Decomposition E F (v j) (R j) (S j) (T j)) ∧
      (∀ a, E a → ∀ j, D₀ a ∧ D₀ (a+v j)) ∧
      ∀ a, E a → 4/5 ≤ μ.probability (fun y =>
        Included (fun j => P y (a + v j)) (U y) (B*t^b) (t^b)) := by
  obtain ⟨C,hC,H⟩ := prepare (V:=V) b hb A ha
  obtain ⟨L,hL,G⟩ := setup (V:=Fin (draws b) → V) C
  refine ⟨C,L,hC,hL,fun B hB => ?_⟩
  obtain ⟨K,N,H'⟩ := H B hB
  refine ⟨K,N,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H' t ht hN
  refine ⟨M,?_⟩
  intro p _ hp D F hd hf
  obtain ⟨D₀,hD₀,hd₀,h₀,H₀⟩ := hM hp hd hf
  refine ⟨D₀,hD₀,hd₀,h₀,?_⟩
  intro Y _ d hdim μ P
  obtain ⟨r,U,E,v,R,S,T,hr,he,⟨h₁,h₂,h₃⟩,hdec,hshift,hprob⟩ := H₀ hdim μ P
  refine ⟨r,U,E,v,R,S,T,hr,he,?_,hdec,hshift,hprob⟩
  have hsize : 2 ≤ t^b := ht.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < t by omega) hb)
  exact G _ hsize he (stack (fun i => (hdec i).first))
    (stack (fun i => (hdec i).second)) (stack (fun i => (hdec i).third)) h₁ h₂ h₃

#print axioms prepare_reference
end Cyclic.Orders.Joint.Response
end
