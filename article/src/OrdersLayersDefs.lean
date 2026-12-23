import OrdersHaarDefs
import OrdersBracketDefs

/-! Simultaneous bounds for each induced layer and all right-nested
brackets, with a bounded continuous test for the chosen factor. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open Sharp (eps)
set_option autoImplicit false
variable {d k n B : ℕ} {G : Model d} {D : ℕ → ℕ} {δ : ℝ}

def Model.Profile (G : Model d) (W : Submodule ℚ (VecQ d)) (D : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → finrank ℚ ((G.layerQ i).map W.mkQ) ≤ D i

def Model.CaptureExact (G : Model d) (f : G.Space → ℂ) (D : ℕ → ℕ) (B : ℕ) (δ : ℝ) : Prop :=
  ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧ G.Profile W D ∧ G.JointCost W B ∧
    ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧ δ ≤ ‖G.pairing f A‖

def HaarAtExact (k n : ℕ) (D : ℕ → ℕ) (B : ℕ) (η : ℝ) : Prop :=
  ∀ {d : ℕ} (G : Model d), G.step = k → ∀ f : G.Readout, (∀ x, ‖f x‖ ≤ 1) →
    eps n ≤ ‖G.meanCube (k+1) f‖ → G.CaptureExact f D B η

def HaarBoundExact (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n →
    HaarAtExact k n (fun i => C*n^(k-i)) (C*n^(k-1)) (eps (C*n))

theorem Model.Profile.total {W : Submodule ℚ (VecQ d)} (h : G.Profile W D) :
    finrank ℚ (VecQ d ⧸ W) ≤ D 1 := by
  have hh := h 1 le_rfl
  rwa [layerQ_one, Submodule.map_top, LinearMap.range_eq_top.mpr W.mkQ_surjective,
    finrank_top] at hh

theorem Model.CaptureExact.capture {f : G.Space → ℂ} (h : G.CaptureExact f D B δ) :
    G.Capture f (D 1) δ := by
  obtain ⟨W,hW,hd,_,ht⟩ := h
  exact ⟨W,hW,hd.total,ht⟩

#print axioms Model.Profile.total
#print axioms Model.CaptureExact.capture
end Cyclic.Orders.Nil
end
