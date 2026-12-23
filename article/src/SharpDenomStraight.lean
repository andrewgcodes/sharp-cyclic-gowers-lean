import SharpDenomStraightPoly
import SharpCoordModeShift

/-! The straightened mode and its exact transformation law under the
integer kernel. The twist no longer depends on the active parameter. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


open scoped Matrix

theorem kernel_integer (χ : Z (count G 3)) (n : Z (count G 1)) :
    realZ n ∈ kernel G χ ↔ M G χ *ᵥ n = 0 := by
  have he : realZ (M G χ *ᵥ n) = (M G χ).map (fun z => (z:ℝ)) *ᵥ realZ n :=
    funext fun i => (Int.castRingHom ℝ).map_mulVec _ _ i
  rw [kernel_eq,LinearMap.mem_ker,Matrix.mulVecLin_apply,← he]
  constructor
  · exact fun h => funext fun i =>
      Int.cast_eq_zero.mp (show ((M G χ *ᵥ n) i:ℝ) = 0 from congrFun h i)
  · intro h
    rw [h]
    ext i
    simp [realZ]

theorem shift_phase (χ : Z (count G 3)) (u : Horiz G) (l : Z (count G 2))
    (t : Horiz G) (n : Z (count G 1)) (ht : t ∈ kernel G χ) (hn : realZ n ∈ kernel G χ) :
    straightPhase G χ u l (t+realZ n) + modePhase G χ n (u+t,l) =
      straightTwist G χ l t (realZ n) + straightPhase G χ u l t := by
  have hM := (kernel_integer G χ n).mp hn
  have h₁ := H_shift G χ u t hn
  have h₂ := H_decompose G χ ht hn
  have hc (x y z) : C G x (y+z) = C G x y + C G x z := by
    rw [← Clinear_apply,map_add,Clinear_apply,Clinear_apply]
  have hc' (x y z) : C G (x+y) z = C G x z + C G y z := by
    rw [← Clinear_apply,map_add,LinearMap.add_apply,Clinear_apply,Clinear_apply]
  simp only [straightPhase,straightTwist,modePhase,hM,add_zero,w₂,w₃,
    map_neg,hc,hc',map_add,H]
  unfold H at h₁ h₂
  linarith only [h₁,h₂]

variable (f : G.Space → ℂ) (χ : Z (count G 3))

theorem straight_norm (u : Horiz G) (l : Z (count G 2)) (t : Horiz G) :
    ‖straight G f χ u l t‖ = ‖mode G f (u+t) l χ‖ := by
  rw [straight,norm_mul,Twist.phase_norm,one_mul]

theorem straight_shift (u : Horiz G) (l : Z (count G 2)) (t : Horiz G) (n : Z (count G 1))
    (ht : t ∈ kernel G χ) (hn : realZ n ∈ kernel G χ) :
    straight G f χ u l (t+realZ n) =
      Gowers.e (straightTwist G χ l t (realZ n)) * straight G f χ u l t := by
  have hm := mode_shift G f (u+t) l χ n
  rw [(kernel_integer G χ n).mp hn,add_zero] at hm
  rw [straight,straight,← add_assoc u t,hm,← mul_assoc,← Twist.phase_add,
    shift_phase G χ u l t n ht hn,Twist.phase_add,mul_assoc]

#print axioms H_decompose
#print axioms shift_phase
#print axioms straight_shift
#print axioms straight_norm
end Cyclic.Sharp.Vertical
end
