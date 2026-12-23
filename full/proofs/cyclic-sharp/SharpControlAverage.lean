import SharpControlAveragePeriod
import SharpControlModeReadout

/-! Projection by the sixfold torus. The projected section transforms
with the same multiplier, is supported on the same active mask, and
is fixed by every real direction of the retained flat. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord MeasureTheory
open scoped Classical Matrix
set_option autoImplicit false
variable {d N s : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} (p : Packet G f χ U N) (i : Primitive (count G 1) s)

lemma slide_meas : Measurable (slide G i) := by
  have h := (i.re.continuous_of_finiteDimensional.measurable.comp
    ((Ext.measurable_rep s).const_smul (6:ℝ)))
  exact h.prodMk measurable_const

lemma projected_meas : Measurable (p.projected i) := by
  have h : Measurable (fun z : Cover G × Torus s => p.signal (z.1 + slide G i z.2)) :=
    p.signal_meas.comp (measurable_fst.add ((slide_meas i).comp measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := haar s)).measurable

lemma projected_bound (hf : ∀ x, ‖f x‖ ≤ 1) (x : Cover G) : ‖p.projected i x‖ ≤ 1 := by
  have h (t : Torus s) : ‖p.signal (x + slide G i t)‖ ≤ 1 := p.signal_bound hf _
  simpa using! norm_integral_le_of_norm_le_const (μ := haar s)
    (f := fun t => p.signal (x + slide G i t)) (Filter.Eventually.of_forall h)

lemma active_passive (U : Split (M G χ)) (x : Cover G) {z : Horiz G} (hz : z ∈ kernel G χ) :
    activeLabel G χ U (x+(z,0)) = activeLabel G χ U x := by
  have h : (U.realEquiv z).1 = 0 := (SparseChart.active_iff G χ U z).mpr hz
  obtain ⟨a,l⟩ := x
  simp only [activeLabel,Prod.mk_add_mk,U.ext_lift,map_add,Prod.fst_add,h,add_zero]

lemma active_shift (U : Split (M G χ)) (x : Cover G) (n : Period G) :
    activeLabel G χ U (x+shiftVector G χ n) = activeLabel G χ U x := by
  rw [activeLabel,activeLabel,shift_lift]

lemma active_meas (U : Split (M G χ)) : Measurable (activeLabel G χ U) :=
  (Ext.measurable_label _).comp ((U.measurable_extEquiv.comp (Ext.measurable_lift _)).fst)

variable {p i}
namespace Flat
variable (h : p.Flat i)
include h

lemma proj_support (x : Cover G) (hx : x ∉ p.kept) : p.projected i x = 0 := by
  have he (t : Torus s) : p.signal (x + slide G i t) = 0 := by
    rw [signal,Set.indicator_of_notMem]
    exact mt (p.kept_passive x (h.radical.passive (flat_mem i _))).mp hx
  change (∫ t : Torus s, p.signal (x + slide G i t) ∂haar s) = 0
  simp [he]

lemma proj_shift (x : Cover G) (n : Period G) :
    p.projected i (x+shiftVector G χ n) =
      Gowers.e (gaugePhase G χ U n x) * p.projected i x := by
  rw [projected,projected,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [add_right_comm,h.signal_shift x (flat_mem i _) n]

lemma signal_reduce (x : Cover G) (v : Vec s) :
    p.signal (x + (i.re ((6:ℝ) • v),0)) =
      p.signal (x + slide G i (Ext.torus v)) := by
  have he : x + (i.re ((6:ℝ) • v),0) = x + slide G i (Ext.torus v) +
      (i.re ((6:ℝ) • realZ (Ext.floorTuple v)),0) := by
    rw [add_assoc,slide]
    congr 1
    rw [Prod.mk_add_mk,← map_add,← smul_add,add_zero]
    exact congrArg (fun y => (i.re ((6:ℝ) • y),(0:MidFreq G))) (Split.split_rep v).symm
  rw [he,h.six_period]

lemma proj_fixed (x : Cover G) {z : Horiz G} (hz : z ∈ realSpace i.K) :
    p.projected i (x+(z,0)) = p.projected i x := by
  rw [← i.range_eq] at hz
  obtain ⟨v,rfl⟩ := hz
  let y := (6:ℝ)⁻¹ • v
  have hy : (6:ℝ) • y = v := smul_inv_smul₀ (by norm_num) v
  change (∫ t, p.signal (x+(i.re v,0)+slide G i t) ∂haar s) =
    ∫ t, p.signal (x+slide G i t) ∂haar s
  rw [← integral_add_left_eq_self (μ := haar s)
    (fun t => p.signal (x + slide G i t)) (Ext.torus y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have he := h.signal_reduce x (y + Ext.rep t)
  rw [Ext.torus_add,Ext.torus_rep,smul_add,hy,map_add] at he
  dsimp only
  rw [add_assoc]
  exact he

lemma retained : SparseChart.Retained G p.span p.origin (realSpace i.K) (p.projected i) := by
  constructor
  · intro a l he
    exact p.kept_coset (x := (a,l)) (by by_contra h';exact he (h.proj_support _ h'))
  intro a l t ht
  simpa only [Prod.mk_add_mk,add_zero] using h.proj_fixed (a,l) ht

end Flat

#print axioms projected_meas
#print axioms Flat.proj_shift
#print axioms Flat.proj_fixed
#print axioms Flat.retained
end Cyclic.Sharp.Vertical.Packet
