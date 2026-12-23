import SharpDenomStraight
import SharpDenomVerticalKernel
import SharpDescentCoverShift

/-! The central change of phase on the real cover. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


abbrev MidFreq := Z (count G 2)
abbrev LabelQ := VecQ (count G 2)
abbrev Period := Z (count G 1)

def actPart : Horiz G →ₗ[ℝ] Horiz G :=
  U.realEquiv.symm.toLinearMap.comp
    ((LinearMap.inl ℝ _ _).comp ((LinearMap.fst ℝ _ _).comp U.realEquiv.toLinearMap))

def passPart : Horiz G →ₗ[ℝ] Horiz G :=
  U.realEquiv.symm.toLinearMap.comp
    ((LinearMap.inr ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp U.realEquiv.toLinearMap))

def Γ (x : Cover G) : ℝ :=
  let u := actPart G χ U x.1
  let t := passPart G χ U x.1
  straightPhase G χ u x.2 t + pairing x.2 (C G t t) / 2

def gauged (f : G.Space → ℂ) (χ : Z (count G 3)) (U : Split (M G χ)) (x : Cover G) : ℂ :=
  Gowers.e (Γ G χ U x) * rawMode G f χ x

def gaugePhase (n : Period G) (x : Cover G) : ℝ :=
  modePhase G χ n x + Γ G χ U (x+shiftVector G χ n) - Γ G χ U x

def R (h t : Horiz G) : ℝ :=
  A G χ h t + pairing χ (D G h (C G t t))/2

def coset (W : Submodule ℚ (LabelQ G)) (l₀ l : MidFreq G) := rat (l-l₀) ∈ W

structure Radical (W : Submodule ℚ (LabelQ G)) (T : Submodule ℝ (Horiz G)) : Prop where
  contains : (Mrat G χ).range ≤ W
  passive : T ≤ kernel G χ
  vanish : ∀ z ∈ T, ∀ l ∈ W, ∀ h, realQ l ⬝ᵥ B G h z = 0

def passivePhase (l₀ : MidFreq G) (n : Horiz G) (x : Cover G) : ℝ :=
  let t := passPart G χ U x.1
  q G χ n + pairing x.2 (C G n n)/2 -
    (pairing l₀ (B G t n) + A G χ t n)/2

def gaugeB (l₀ : MidFreq G) (n z : Horiz G) : ℝ :=
  let h := actPart G χ U n
  let w := passPart G χ U n
  pairing l₀ (B G h z) + R G χ h z - (pairing l₀ (B G z w) + A G χ z w)/2

theorem splitParts (x : Horiz G) :
    actPart G χ U x + passPart G χ U x = x := by
  change U.realEquiv.symm ((U.realEquiv x).1,0) +
    U.realEquiv.symm (0,(U.realEquiv x).2) = x
  rw [← map_add]
  simp

theorem pass_mem (x : Horiz G) : passPart G χ U x ∈ kernel G χ := by
  rw [kernel_eq,LinearMap.mem_ker]
  exact U.real_kernel (U.realEquiv x).2

theorem act_pass (x : Horiz G) : actPart G χ U (passPart G χ U x) = 0 := by
  simp [actPart,passPart]

theorem pass_act (x : Horiz G) : passPart G χ U (actPart G χ U x) = 0 := by
  simp [actPart,passPart]

theorem pass_pass (x : Horiz G) : passPart G χ U (passPart G χ U x) = passPart G χ U x := by
  simp [passPart]

theorem act_act (x : Horiz G) : actPart G χ U (actPart G χ U x) = actPart G χ U x := by
  simp [actPart]

theorem act_of_mem {x : Horiz G} (h : x ∈ kernel G χ) : actPart G χ U x = 0 := by
  rw [← inclusion_range G χ U] at h
  obtain ⟨y,rfl⟩ := h
  simp [inclusion,actPart]

theorem pass_of_mem {x : Horiz G} (h : x ∈ kernel G χ) : passPart G χ U x = x := by
  simpa only [act_of_mem G χ U h,zero_add] using splitParts G χ U x

theorem gauged_shift (f : G.Space → ℂ) (n : Period G) (x : Cover G) :
    gauged G f χ U (x+shiftVector G χ n) =
      Gowers.e (gaugePhase G χ U n x) * gauged G f χ U x := by
  rw [gauged,gauged,raw_shift,← mul_assoc,← mul_assoc,← Twist.phase_add,← Twist.phase_add,
    gaugePhase,sub_add_cancel,add_comm]

theorem gauged_norm (f : G.Space → ℂ) (x : Cover G) :
    ‖gauged G f χ U x‖ = ‖rawMode G f χ x‖ := by
  rw [gauged,norm_mul,Twist.phase_norm,one_mul]

#print axioms pass_mem
#print axioms gauged_shift
end Cyclic.Sharp.Vertical
end
