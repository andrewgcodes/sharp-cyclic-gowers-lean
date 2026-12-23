import SharpLinkSignal
import SharpLinkPhase
import SharpPartnersBridge

/-! The cut on the active factor is imposed on every vertex. The cubic
change of phase cancels before reduction to the fundamental cell. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord Finset
open scoped Classical ComplexConjugate
set_option autoImplicit false
variable {d N : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} (p : Packet G f χ U N)

def angular (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ)) (x : Extension G χ) :=
  Gowers.e (Γ G χ U (Ext.sectionRep x))

def phase (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ)) :=
  Reflect.integrand (coverPhase G χ) (Reflect.same (fun x => conj (angular G χ U x)))

theorem phase_valid : Reflect.Phase (phase G χ U) := by
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  have hm : Measurable (angular G χ U) :=
    he.measurable.comp ((Γ_measurable G χ U).comp (Ext.measurable_sectionRep _))
  exact (coverPhase_valid G χ).change (Complex.continuous_conj.measurable.comp hm)
    (fun x => by rw [Complex.norm_conj]; exact Twist.phase_norm _)

theorem value_eq (x : Extension G χ) :
    Lifted.value (M G χ) p.signal x = angular G χ U x * p.keep.indicator (cellMode G f χ) x := by
  have h : Ext.sectionRep x ∈ p.kept ↔ x ∈ p.keep := by
    rw [kept,Set.mem_preimage,Ext.lift_sectionRep]
  simp only [Lifted.value,signal,Set.indicator,h]
  split
  · rfl
  · rw [mul_zero]

theorem value_mixed :
    Reflect.integrand (phase G χ U) (Reflect.same (Lifted.value (M G χ) p.signal)) =
      Reflect.integrand (coverPhase G χ) (Reflect.same (p.keep.indicator (cellMode G f χ))) := by
  rw [funext p.value_eq]
  exact Reflect.change_value _ _ (fun _ => Twist.phase_norm _)

theorem realize (z : Star.Param (Extension G χ)) :
    Lifted.raw4 p.signal z =
      Reflect.integrand (phase G χ U) (Reflect.same (Lifted.value (M G χ) p.signal)) z := by
  rw [p.value_mixed,Reflect.internal_identity]
  by_cases h : z ∈ Reflect.internal p.keep
  · rw [Set.indicator_of_mem h,← coverCube_eq]
    unfold Lifted.raw4 coverCube
    rw [← gauged_cube G χ U]
    unfold Gowers.cube
    apply prod_congr rfl
    intro w _
    have hx : Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i))
        (Ext.sectionRep z.1) w ∈ p.kept := by
      rw [kept,Set.mem_preimage,lift_vertex]
      exact h w
    rw [Reflect.same,signal,Set.indicator_of_mem hx]
    rfl
  · rw [Set.indicator_of_notMem h,Lifted.raw4,Gowers.cube]
    change ¬∀ w, Reflect.vertex z w ∈ p.keep at h
    obtain ⟨w,hw⟩ := not_forall.mp h
    apply prod_eq_zero (mem_univ w)
    have hx : Gowers.vertex (fun i => Ext.sectionRep (Reflect.dirs z i))
        (Ext.sectionRep z.1) w ∉ p.kept := by
      rw [kept,Set.mem_preimage,lift_vertex]
      exact hw
    rw [Reflect.same,signal,Set.indicator_of_notMem hx]
    simp [Gowers.twist]

theorem high (hf : ∀ x, ‖f x‖ ≤ 1) :
    eps (16*N) ≤ (Reflect.mixed (Ext.μ (M G χ)) (phase G χ U)
      (Reflect.same (Lifted.value (M G χ) p.signal))).re := by
  have hm := f.continuous.measurable
  have hT := coverPhase_valid G χ
  have hc := cellMode_measurable G hm χ
  have hp := cellMode_power G hm hf χ
  have hs := p.signed
  rw [Mode.I,Star.signed_fibre U.ext_haar_symm U.measurable_extEquiv hc hp hT p.meas] at hs
  rw [mul_comm,Star.eps_multiple,Reflect.mixed,p.value_mixed]
  exact Reflect.masked_lower hp hT hc p.keep_meas (by unfold eps; positivity) hs

theorem fibre (hf : ∀ x, ‖f x‖ ≤ 1) : Lifted.FibreBound (M G χ) p.signal := by
  have h (a : Torus (count G 1)) (l : MidFreq G) :
      ‖Lifted.value (M G χ) p.signal (Ext.mk (M G χ) a l)‖^2 ≤
        ‖mode G f (Ext.rep a) l χ‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (p.signal_norm _) _
  have hs a := (mode_parseval G f.continuous (Ext.rep a) χ).summable
  have ht a := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (h a) (hs a)
  exact ⟨ht,fun a => ((ht a).tsum_le_tsum (h a) (hs a)).trans
    (mode_mass G f.continuous hf _ χ)⟩

theorem data (hf : ∀ x, ‖f x‖ ≤ 1) :
    Lifted.Data (M G χ) (gaugePhase G χ U) p.signal := by
  have h := cellMode_square G f.continuous.measurable hf χ
  have hm := p.signal_meas.comp (Ext.measurable_sectionRep (M G χ))
  have ht (x : Extension G χ) :
      ‖Lifted.value (M G χ) p.signal x‖^2 ≤ Star.square (cellMode G f χ) x :=
    pow_le_pow_left₀ (norm_nonneg _) (p.signal_norm _) _
  have hi : Integrable (fun x => ‖Lifted.value (M G χ) p.signal x‖^2) (Ext.μ (M G χ)) := by
    refine h.integrable.mono' (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht x
  exact ⟨p.signal_meas,p.signal_bound hf,hi,(integral_mono hi h.integrable ht).trans h.subprob,
    p.signal_shift,gaugePhase_degree G χ U⟩

#print axioms phase_valid
#print axioms realize
#print axioms high
#print axioms data
#print axioms fibre
end Cyclic.Sharp.Vertical.Packet
end
