import SharpPartnersClock

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {r p : ℕ}

namespace Clock

variable {δ : ℝ}

def fixed (r : ℕ) (u : Vec r) (x : Vec (dim r)) :=
  let g := read r x
  Gowers.e (Resolution.ev g.A (g.B ()) (g.p.v ()) u)

lemma fixed_continuous (r : ℕ) (u : Vec r) : Continuous (fixed r u) := by
  have hc : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  apply hc.comp
  unfold read Shift.read Resolution.ev Resolution.quad Resolution.lin Resolution.row
    Resolution.diag Resolution.dot
  fun_prop

lemma phase_continuousAt {x : Vec (dim r)} (h : ∀ i, gap (time r x i) ≠ 0) :
    ContinuousAt (phase r) x := by
  apply (fixed_continuous r (arg (time r x))).continuousAt.congr
  filter_upwards [stable h] with y hy
  change fixed r (arg (time r x)) y = fixed r (arg (time r y)) y
  rw [arg,arg,hy]

def masked (r : ℕ) (δ : ℝ) (x : Vec (dim r)) : ℂ :=
  (mask δ (time r x):ℂ) * phase r x

lemma norm_masked (hd : 0 < δ) (x : Vec (dim r)) : ‖masked r δ x‖ = mask δ (time r x) := by
  rw [masked,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (mask_nonneg hd _)]

lemma masked_continuous (r : ℕ) (hd : 0 < δ) : Continuous (masked r δ) := by
  have ht := (mask_continuous δ).comp (time_continuous r)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∀ i, gap (time r x i) ≠ 0
  · exact (Complex.continuous_ofReal.comp ht).continuousAt.mul (phase_continuousAt h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := mask_zero δ (time r x) hi
  have hz : masked r δ x = 0 := by simp [masked,he]
  rw [ContinuousAt,hz]
  apply squeeze_zero_norm (fun y => (norm_masked hd y).le)
  rw [← he]
  exact ht.tendsto x

lemma masked_equiv {x y : Vec (dim r)} (h : (model r).EquivMod x y) (δ : ℝ) :
    masked r δ x = masked r δ y := by
  rw [masked,masked,phase_equiv h]
  obtain ⟨k,hk,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨l,hl⟩ := integral_vec (time_integral_of_integral hk)
  rw [sum_time,hl,mask_add]

def output (r : ℕ) (hd : 0 < δ) : Regular.Readout (model r) where
  toFun := Quotient.lift (fun v : (model r).Point => masked r δ v)
    (fun _ _ h => masked_equiv (QuotientGroup.leftRel_apply.mp h) δ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (model r).lattice).continuous_iff.mpr
    (masked_continuous r hd)

lemma output_project (hd : 0 < δ) (x : Vec (dim r)) :
    output r hd ((model r).project x) = masked r δ x := rfl

lemma output_unit (r : ℕ) (hd : 0 < δ) (x : (model r).Space) :
    ‖output r hd x‖ ≤ 1 := by
  obtain ⟨u,rfl⟩ := (model r).project_surjective x
  rw [output_project,norm_masked hd]
  exact mask_le hd _

lemma pure (r : ℕ) (hd : 0 < δ) : Pure r (output r hd) := by
  intro c x
  obtain ⟨u,rfl⟩ := (model r).project_surjective x
  rw [Model.leftAction_project,output_project,output_project,masked,masked,
    time_center,phase_center]
  ring

lemma error (hd : 0 < δ) (x : Vec (dim r)) :
    ‖phase r x - output r hd ((model r).project x)‖ = 1 - mask δ (time r x) := by
  rw [output_project,masked,← one_sub_mul,norm_mul,phase_norm,mul_one,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (mask_le hd _))]

#print axioms masked_continuous
#print axioms pure
#print axioms error
end Clock

end Cyclic.Sharp.Obstruction
end
