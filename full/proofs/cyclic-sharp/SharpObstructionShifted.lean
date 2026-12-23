import SharpObstructionUniform
import SharpShortLocalNet

/-! Approximation inside the class of suspended readouts. Keeping the
clock-fibre identity at the net centres avoids any increase in the
competitor dimension. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Finset
open Control.Period (H)
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {r d : ℕ} {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}

def ClockSmall (u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p) : Prop :=
  ∀ {F : Regular.Readout (model r)}, Pure r F → ∀ {d : ℕ} (J : Model d), d < dim r →
    ∀ B : Regular.Readout (H J), LocalTest J B → ∀ {ε : ℝ}, 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ v : Cycle (H J) p,
      Ticking J v → ‖𝔼 x, F ((model r).project ((u p).rep x)) *
        conj (B ((H J).project (v.rep x)))‖ ≤ ε

theorem uniform_clock (h : ClockSmall u) {ε : ℝ} (he : 0 < ε)
    (J : Model d) (hd : d < dim r) (L : ℝ≥0) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ v : Cycle (H J) p, Ticking J v → ∀ B : Regular.Readout (H J),
      LocalTest J B → (∀ x, ‖B x‖ ≤ 1) → LipschitzWith L B →
        ‖𝔼 x, signal r (u p) x * conj (B ((H J).project (v.rep x)))‖ ≤ ε := by
  have hη : 0 < ε/3 := by positivity
  obtain ⟨F,Q,hpure,h1,happrox⟩ := pure_approx r hη
  obtain ⟨S,hS,hnet⟩ := local_net J L hη
  choose P hP using fun B : S => h hpure J hd B.val (hS _ B.property).1 hη
  refine ⟨max Q (univ.sup P),?_⟩
  intro p _ hp ht v hv B hb hu hl
  obtain ⟨A,ha,hA⟩ := hnet B hb hu hl
  have hpa := hP ⟨A,ha⟩ p hp ((le_sup (f := P) (mem_univ _)).trans (le_of_max_le_right ht)) v hv
  have herror := happrox p hp (le_of_max_le_left ht) (u p)
  have h' := compare_pairing (signal r (u p)) (fun x => F ((model r).project ((u p).rep x)))
    (fun x => B ((H J).project (v.rep x))) (fun x => A ((H J).project (v.rep x)))
    (fun _ => hu _) (fun _ => h1 _) herror (fun _ => hA _) hpa
  exact h'.trans (by linarith)

def Unrestricted (d : ℕ) (f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ) : Prop :=
  ∀ (M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ e, e < d → ∀ J : Model e, J.PresentationHeight M →
        ∀ g : ℤ → Vec e, J.Curve g → ∀ F : J.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → J.WordLipschitz L F →
            ‖𝔼 x, f p x * conj (F (J.project (g x.val)))‖ ≤ ε

#print axioms uniform_clock
end Cyclic.Sharp.Obstruction
end
