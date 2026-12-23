import SharpNetworkSplit
import SharpCoordMode
import SharpDenomStraightDefs
import SharpDenomVerticalKernel
import SharpGowersEdge

/-! Passive Fourier sections in the split horizontal coordinates. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

abbrev Act := Vec (M G χ).rank
abbrev Pass := Vec (count G 1 - (M G χ).rank)
abbrev PassZ := Z (count G 1 - (M G χ).rank)
abbrev Label := Z (count G 2)

def active : Act G χ →ₗ[ℝ] Horiz G :=
  U.realEquiv.symm.toLinearMap.comp (LinearMap.inl ℝ _ _)

theorem active_apply (a : Act G χ) : active G χ U a = U.realEquiv.symm (a,0) := rfl

theorem join_axes (a : Act G χ) (t : Pass G χ) :
    active G χ U a + inclusion G χ U t = U.realEquiv.symm (a,t) := by
  rw [active_apply,inclusion_apply,← map_add]
  simp

theorem in_kernel (t : Pass G χ) : inclusion G χ U t ∈ kernel G χ := by
  rw [← inclusion_range G χ U]
  exact LinearMap.mem_range_self _ _

def lattice (n : PassZ G χ) : Z (count G 1) := U.intEquiv.symm (0,n)

lemma cast_lattice (n : PassZ G χ) :
    realZ (lattice G χ U n) = inclusion G χ U (Twist.castZ n) := by
  have h := U.real_cast_symm 0 n
  rw [Split.cast_zero] at h
  exact h.symm

lemma cast_axis {k : ℕ} (i : Fin k) :
    Twist.castZ (Pi.single i 1) = axis i 1 := by
  funext j
  by_cases h : j = i <;> simp [Twist.castZ,axis,h]

lemma axis_integral (i : Fin (count G 1 - (M G χ).rank)) :
    Coord.integral (inclusion G χ U (axis i 1)) := by
  rw [← cast_axis,← cast_lattice]
  exact integral_realZ _

def Fmode (f : G.Space → ℂ) (χ : Z (count G 3)) (U : Split (M G χ))
    (a : Act G χ) (l : Label G) (t : Pass G χ) :=
  straight G f χ (active G χ U a) l (inclusion G χ U t)

def twistForm (l : Label G) (x y : Pass G χ) :=
  -pairing l (C G (inclusion G χ U x) (inclusion G χ U y)) -
    A G χ (inclusion G χ U x) (inclusion G χ U y) / 2

def twistPhase (n : PassZ G χ) := Gowers.e (q G χ (inclusion G χ U (Twist.castZ n)))

def skew (l : Label G) (x y : Pass G χ) :=
  -pairing l (B G (inclusion G χ U x) (inclusion G χ U y)) -
    A G χ (inclusion G χ U x) (inclusion G χ U y)

lemma skew_eq (l : Label G) (x y : Pass G χ) :
    skew G χ U l x y = twistForm G χ U l x y - twistForm G χ U l y x := by
  simp only [skew,B,twistForm,A,map_sub]
  ring

lemma skew_integral (l : Label G) (i j : Fin (count G 1 - (M G χ).rank)) :
    ∃ m : ℤ, skew G χ U l (axis i 1) (axis j 1) = (m : ℝ) := by
  obtain ⟨b,hb⟩ := pairing_whole l
    (B_integral G (axis_integral G χ U i) (axis_integral G χ U j))
  obtain ⟨c,hc⟩ := A_integral G χ (axis_integral G χ U i) (axis_integral G χ U j)
  exact ⟨-b-c,by rw [skew,hb,hc,Int.cast_sub,Int.cast_neg]⟩

def twistMatrix (l : Label G) : Twist.IMat (count G 1 - (M G χ).rank) :=
  Matrix.of fun i j => (skew_integral G χ U l i j).choose

lemma twist_entry (l : Label G) (i j) :
    (twistMatrix G χ U l i j : ℝ) = skew G χ U l (axis i 1) (axis j 1) :=
  (skew_integral G χ U l i j).choose_spec.symm

lemma Fmode_norm (f : G.Space → ℂ) (a : Act G χ) (l : Label G) (t : Pass G χ) :
    ‖Fmode G f χ U a l t‖ = ‖mode G f (U.realEquiv.symm (a,t)) l χ‖ := by
  rw [Fmode,straight,norm_mul,Twist.phase_norm,one_mul,join_axes]

#print axioms skew_integral
#print axioms Fmode_norm

end Cyclic.Sharp.Vertical.Mode
end
