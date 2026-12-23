import SharpLinkPacket
import SharpDenomGauge
import SharpGowersRadicalDefs

/-! The actual gauged coefficient on the real cover, retaining only
the selected active labels. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord
open scoped Classical Matrix
set_option autoImplicit false
variable {d N : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} (p : Packet G f χ U N)

def keep := activeMask G χ U p.cut

def kept := Ext.lift (M G χ) ⁻¹' p.keep

def signal := p.kept.indicator (gauged G f χ U)

lemma keep_meas : MeasurableSet p.keep := activeMask_measurable G χ U p.meas

lemma kept_meas : MeasurableSet p.kept := Ext.measurable_lift _ p.keep_meas

lemma signal_meas : Measurable p.signal :=
  (gauged_measurable G χ U f.continuous).indicator p.kept_meas

lemma kept_shift (x : Cover G) (n : Period G) :
    x + shiftVector G χ n ∈ p.kept ↔ x ∈ p.kept := by
  simp only [kept,Set.mem_preimage,shift_lift]

theorem signal_shift (n : Period G) (x : Cover G) :
    p.signal (x+shiftVector G χ n) = Gowers.e (gaugePhase G χ U n x) * p.signal x := by
  by_cases hx : x ∈ p.kept
  · rw [signal,Set.indicator_of_mem ((p.kept_shift x n).mpr hx),Set.indicator_of_mem hx,
      gauged_shift]
  · rw [signal,Set.indicator_of_notMem (mt (p.kept_shift x n).mp hx),
      Set.indicator_of_notMem hx,mul_zero]

theorem kept_coset {x : Cover G} (hx : x ∈ p.kept) :
    coset G p.span p.origin x.2 := by
  obtain ⟨a,l⟩ := x
  change (U.extEquiv (Ext.lift (M G χ) (a,l))).1 ∈ p.cut at hx
  rw [U.ext_lift] at hx
  have h := p.support _ hx
  let n := Ext.floorTuple (U.realEquiv a).1
  let m := U.intEquiv.symm (n,0)
  have hm : M G χ *ᵥ m = U.active *ᵥ n := U.inverse_factor _ _
  have hr : rat (U.active *ᵥ n) ∈ p.span := by
    apply p.contains
    refine ⟨rat m,?_⟩
    rw [← hm]
    ext j
    simp [rat,Mrat,Matrix.mulVec,dotProduct]
  change rat (l-U.active *ᵥ n-p.origin) ∈ p.span at h
  change rat (l-p.origin) ∈ p.span
  rw [show rat (l-p.origin) = rat (l-U.active *ᵥ n-p.origin) + rat (U.active *ᵥ n) by
    ext i; simp [rat]; ring]
  exact p.span.add_mem h hr

theorem kept_passive (x : Cover G) {z : Horiz G} (hz : z ∈ kernel G χ) :
    x + (z,0) ∈ p.kept ↔ x ∈ p.kept := by
  have h : (U.realEquiv z).1 = 0 := by
    rw [← inclusion_range G χ U] at hz
    obtain ⟨y,rfl⟩ := hz
    simp [inclusion]
  obtain ⟨a,l⟩ := x
  change (U.extEquiv (Ext.lift (M G χ) (a+z,l+0))).1 ∈ p.cut ↔
    (U.extEquiv (Ext.lift (M G χ) (a,l))).1 ∈ p.cut
  simp only [U.ext_lift,map_add,Prod.fst_add,h,add_zero]

theorem signal_norm (x : Cover G) : ‖p.signal x‖ ≤ ‖rawMode G f χ x‖ := by
  by_cases hx : x ∈ p.kept
  · rw [signal,Set.indicator_of_mem hx,gauged_norm]
  · rw [signal,Set.indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem signal_bound (hf : ∀ x, ‖f x‖ ≤ 1) (x : Cover G) : ‖p.signal x‖ ≤ 1 :=
  (p.signal_norm x).trans (mode_bound G hf _ _ _)

#print axioms kept_coset
#print axioms kept_passive
#print axioms signal_shift
end Cyclic.Sharp.Vertical.Packet
end
