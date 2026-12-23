import OrdersPilotSix

/-! Combine the two directions at each numerical label. The
common set for that label is selected before the two probes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} (X : Q.Clocks W k)

def missing : Fin 6 → Fin 3 := ![1,2,0,2,0,1]

def joined (S : Fin 6 → Finset (ZMod p →+ Space Q.U W)) :
    Fin 3 → Finset (ZMod p →+ Space Q.U W) :=
  ![S 2 ∪ S 4,S 0 ∪ S 5,S 1 ∪ S 3]

lemma joins (S : Fin 6 → Finset (ZMod p →+ Space Q.U W)) (i : Fin 6) :
    S i ⊆ joined S (missing i) := by
  fin_cases i
  · exact subset_union_left
  · exact subset_union_left
  · exact subset_union_left
  · exact subset_union_right
  · exact subset_union_right
  exact subset_union_right

variable {A J K t b : ℕ} {E : Point (ZMod p) → Prop}

structure Both (A J K t b : ℕ) (E : Point (ZMod p) → Prop) where
  S : Fin 3 → Finset (ZMod p →+ Space Q.U W)
  controlled : ∀ i, Probe.Controlled (S i) (J*t^(2*b+1)+J*t^(2*b+1)) (A*t^b)
    (8*t^b) (J*t^(b+1)+J*t^(b+1))
  dim : Fin 6 → ℕ
  Z : ∀ i, ZMod p → Vec (dim i)
  lifts : ∀ i, Lifts (K*t^b) (Z i)
  lands : ∀ i a v, (X.tasks i).valid v → (∑ j, v.2 j = 0) → eval (Z i ∘ v.1) v.2 = 0 →
    eps k ≤ pr (Pilot.Star (E ∘ (X.tasks i).order) a v) →
    ((X.tasks i).clocks a).P v ∈ S (missing i)

theorem combine (h : ∀ i, Pilot.Fits (X.tasks i) A J K t b E) :
    Nonempty (X.Both A J K t b E) := by
  unfold Pilot.Fits Pilot.Result at h
  choose S d Z hs hz h using h
  refine ⟨⟨joined S,?_,d,Z,hz,?_⟩⟩
  · intro i
    fin_cases i
    · exact (hs 2).union (hs 4)
    · exact (hs 0).union (hs 5)
    exact (hs 1).union (hs 3)
  intro i a v hv h0 hy he
  exact joins S i (h i a v hv h0 hy he)

#print axioms combine
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
