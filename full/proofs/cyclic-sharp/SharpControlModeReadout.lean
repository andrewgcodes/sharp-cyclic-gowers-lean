import SharpControlModePhase
import SharpControlModePacket

/-!
# Kernel invariance of retained mode readouts

Every term is invariant on the real cover. Consequently any fixed
function of the vector of terms is invariant, including an infinite
sum followed by clipping. The existence or convergence of a Fourier
representation is separate from this pointwise statement.
-/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (χ : Z (count G 3))
  (U : Cyclic.Sharp.Split (M G χ)) {l₀ : MidFreq G}
  {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}
  {w : Cover G → ℂ}

def terms (w : Cover G → ℂ) (g : Vec d) (l : MidFreq G) : ℂ :=
  w (part G 1 g,l) * Gowers.e (phase G χ U l g)

structure Retained (W : Submodule ℚ (LabelQ G)) (l₀ : MidFreq G)
    (T : Submodule ℝ (Horiz G)) (w : Cover G → ℂ) : Prop where
  support : ∀ a l, w (a,l) ≠ 0 → coset G W l₀ l
  fixed : ∀ a l, ∀ t ∈ T, w (a+t,l) = w (a,l)

lemma terms_fixed (hR : Radical G χ W T)
    (ho : ∀ z ∈ T, ∀ x, obstruction G χ l₀ x z = 0)
    (hw : Retained G W l₀ T w) {k : Vec d} (hk : K G χ l₀ W T k) (g : Vec d) :
    terms G χ U w (G.mul g k) = terms G χ U w g := by
  funext l
  rw [terms,terms,first_mul,hw.fixed _ _ _ hk.1]
  by_cases hv : w (part G 1 g,l) = 0
  · rw [hv,zero_mul,zero_mul]
  rw [phase_invariant G χ U hR ho hk (hw.support _ _ hv)]

theorem readout_fixed (hR : Radical G χ W T)
    (ho : ∀ z ∈ T, ∀ x, obstruction G χ l₀ x z = 0)
    (hw : Retained G W l₀ T w) (H : (MidFreq G → ℂ) → ℂ) {J : G.Space → ℂ}
    (he : ∀ g, J (G.project g) = H (terms G χ U w g)) :
    constantAlong G (K G χ l₀ W T) J := by
  intro g k hk
  rw [he,he,terms_fixed G χ U hR ho hw hk]

theorem series_fixed (hR : Radical G χ W T)
    (ho : ∀ z ∈ T, ∀ x, obstruction G χ l₀ x z = 0)
    (hw : Retained G W l₀ T w) {J : G.Space → ℂ}
    (he : ∀ g, J (G.project g) = ∑' l, terms G χ U w g l) :
    constantAlong G (K G χ l₀ W T) J :=
  readout_fixed G χ U hR ho hw (fun v => ∑' l, v l) he

#print axioms terms_fixed
#print axioms readout_fixed
#print axioms series_fixed
end Cyclic.Sharp.Vertical.SparseChart
