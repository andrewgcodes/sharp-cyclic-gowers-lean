import SharpDenomGauge
import SharpCoordDualChar

/-! The linear part of a radical period gives a character on the
extension. To check the graph periods we compare the two orders of
lattice translation on a witness with one prescribed nonzero mode. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d s : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} (l₀ : MidFreq G)

namespace Cocycle

def exponent (z : Horiz G) (x : Cover G) : ℝ :=
  gaugeForm G χ U l₀ x.1 z - passiveLinear G χ U l₀ z x

lemma exponent_eq (z : Horiz G) (x : Cover G) :
    exponent G χ U l₀ z x =
      obstruction G χ l₀ x.1 z - pairing x.2 (C G z z)/2 := by
  unfold exponent
  rw [gaugeForm_apply]
  have h := congrArg (fun a => obstruction G χ l₀ a z) (splitParts G χ U x.1)
  simp only [map_add,LinearMap.add_apply] at h
  rw [← h,obstruction_apply G χ l₀ (passPart G χ U x.1)]
  change _ - (pairing x.2 (C G z z) / 2 -
    (pairing l₀ (B G (passPart G χ U x.1) z) + evenA G χ (passPart G χ U x.1) z)/2) = _
  ring

lemma commuting (x : Cover G) (m n : Period G) :
    Gowers.e (gaugePhase G χ U n (x+shiftVector G χ m)) * Gowers.e (gaugePhase G χ U m x) =
    Gowers.e (gaugePhase G χ U m (x+shiftVector G χ n)) * Gowers.e (gaugePhase G χ U n x) := by
  obtain ⟨f,hf⟩ := mode_nonzero G x.1 x.2 χ
  have h : gauged G f χ U x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hf
  apply mul_right_cancel₀ h
  rw [mul_assoc,mul_assoc,← gauged_shift,← gauged_shift,← gauged_shift,← gauged_shift,
    add_right_comm]

lemma origin_mem (W : Submodule ℚ (LabelQ G)) : coset G W l₀ l₀ := by
  rw [coset,sub_self,show rat (0 : MidFreq G) = 0 by ext; simp [rat]]
  exact W.zero_mem

lemma period_mem (hT : Radical G χ W T) (m : Period G) :
    coset G W l₀ (l₀ + M G χ *ᵥ m) := by
  rw [coset,add_sub_cancel_left]
  apply hT.contains
  exact ⟨rat m,funext fun j => ((Int.castRingHom ℚ).map_mulVec (M G χ) m j).symm⟩

lemma phase_law (hT : Radical G χ W T) {n : Period G} (hn : realZ n ∈ T)
    {x : Cover G} (hx : coset G W l₀ x.2) :
    gaugePhase G χ U n x = q G χ (realZ n) + passiveLinear G χ U l₀ (realZ n) x := by
  rw [gaugePhase_radical G χ U hT hn hx,passive_affine G χ U l₀ (hT.passive hn)]

theorem periodic (hT : Radical G χ W T) {n : Period G} (hn : realZ n ∈ T)
    (m : Period G) : Gowers.e (exponent G χ U l₀ (realZ n) (shiftVector G χ m)) = 1 := by
  let x : Cover G := (0,l₀)
  have hx : coset G W l₀ x.2 := origin_mem G l₀ W
  have hm : coset G W l₀ (x+shiftVector G χ m).2 := period_mem G χ l₀ hT m
  have hn' : shiftVector G χ n = (realZ n,0) := by
    rw [shiftVector,(kernel_integer G χ n).mp (hT.passive hn)]
  have h := commuting G χ U x m n
  rw [phase_law G χ U l₀ hT hn hm,phase_law G χ U l₀ hT hn hx,hn',
    gaugePhase_bilinear G χ U hT hn hx,map_add] at h
  let A := q G χ (realZ n) + passiveLinear G χ U l₀ (realZ n) (x + shiftVector G χ m) +
    gaugePhase G χ U m x
  have he : Gowers.e A = Gowers.e (A + exponent G χ U l₀ (realZ n) (shiftVector G χ m)) := by
    rw [← Twist.phase_add,← Twist.phase_add] at h
    dsimp only [A,exponent]
    rw [map_add, h]
    congr 1
    change _ = _ + (gaugeForm G χ U l₀ (realZ m) (realZ n) - _)
    ring
  rw [Twist.phase_add A] at he
  exact mul_left_cancel₀ (show Gowers.e A ≠ 0 from Complex.exp_ne_zero _)
    (he.symm.trans (mul_one _).symm)

#print axioms exponent_eq
#print axioms periodic
end Cocycle
end Cyclic.Sharp.Vertical
end
