import SharpObstructionShifted
import SharpControlClock
import SharpDescentObstruction

/-! Cancellation against integer curves in the original dimension.
The suspension uses a larger space, but only the dimension seen at
one fixed clock value enters the argument. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Finset
open Control.Period (H)
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false

variable {r d M : ℕ} {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}

theorem small_segment (h : ClockSmall u) {ε : ℝ} (he : 0 < ε) (L : ℝ≥0)
    (hd : d < dim r) (J : Model d) (hM : J.PresentationHeight M) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : ℤ → Vec d, J.Curve g → ∀ F : J.Space → ℂ,
        (∀ x, ‖F x‖ ≤ 1) → J.WordLipschitz L F →
          ‖𝔼 x : ZMod p, signal r (u p) x * conj (F (J.project (g x.val)))‖ ≤ ε := by
  let R := 8/ε
  let A := (L:ℝ)*dim r
  have hR : 0 < R := by unfold R;positivity
  have ha : 0 ≤ A := by unfold A;positivity
  have hM' : J.PresentationHeight (max 1 M) := fun i j k =>
    (hM i j k).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨P,hP⟩ := uniform_clock h (half_pos he) J hd
    (Real.toNNReal (segmentBudget (dim r) (max 1 M) A R))
  refine ⟨max P ⌈R⌉₊,?_⟩
  intro p _ hp ht g hg F hf hl
  have hsize : R ≤ p := (Nat.le_ceil R).trans (Nat.cast_le.mpr (le_of_max_le_right ht))
  have hdec := word_decoder (G := J) hf hl hd.le
  obtain ⟨v,hv,B,hb,hu,hL,hh⟩ := clock_lift hd.le (le_max_left _ _) hM' ha hR hsize hg hdec
  have htest := hP p hp (le_of_max_le_left ht) v hv B hb hu hL
  refine (segment_error (a := fun x : ZMod p => F (J.project (g x.val)))
    (b := fun x => B ((H J).project (v.rep x))) (fun x => (signal_norm (u p) x).le)).trans ?_
  apply (add_le_add htest hh).trans
  unfold R
  rw [div_div_eq_mul_div]
  exact le_of_eq (by ring)

theorem unrestricted (h : ClockSmall u) :
    Unrestricted (dim r) (fun p _ => signal r (u p)) := by
  intro M L ε he
  let T (d : ℕ) := (finite_models d M).toFinset
  have aux (i : Fin (dim r)) (G : T i.val) := small_segment h he L i.isLt G.val
    ((finite_models i.val M).mem_toFinset.mp G.property)
  choose P H using aux
  refine ⟨univ.sup (fun i : Fin (dim r) => univ.sup (P i)),?_⟩
  intro p _ hp ht d hd G hG
  let i : Fin (dim r) := ⟨d,hd⟩
  let J : T i.val := ⟨G,(finite_models _ M).mem_toFinset.mpr hG⟩
  have hq : P i J ≤ p := (le_sup (f := P i) (mem_univ J)).trans
    ((le_sup (f := fun k : Fin (dim r) => univ.sup (P k)) (mem_univ i)).trans ht)
  exact H i J p hp hq

#print axioms unrestricted
end Cyclic.Sharp.Obstruction
end
