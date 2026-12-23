import OrdersPartnersLowerPhase
import SharpPartnersClock

noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Finset Balance Filter Topology
open Sharp.Obstruction (rounded)
open Sharp.Vertical (realZ)
open scoped Classical BigOperators
set_option autoImplicit false

variable {m r p : ℕ}

namespace Cutoff
open Sharp.Obstruction.Clock
variable {δ : ℝ}

lemma time_cont (m r : ℕ) : Continuous (time m r) :=
  continuous_pi fun i => continuous_apply (key (.time i : Slot m r))

lemma stable {x : Vec (dim m r)} (h : ∀ i, gap (time m r x i) ≠ 0) :
    ∀ᶠ y in 𝓝 x, rounded (time m r y) = rounded (time m r x) := by
  have ht (i) : ∀ᶠ y in 𝓝 x, ⌊time m r y i + 1/2⌋ = ⌊time m r x i + 1/2⌋ :=
    ((continuous_apply i).comp (time_cont m r)).continuousAt.eventually (stable_round (h i))
  exact (eventually_all.mpr ht).mono fun _ hy => funext hy

def fixed (m r : ℕ) (u : Vec (m*r)) (x : Vec (dim m r)) :=
  Gowers.e (eval (read m r x).c u)

lemma fixed_continuous (m r : ℕ) (u : Vec (m*r)) : Continuous (fixed m r u) := by
  have he : Continuous Gowers.e := by unfold Gowers.e; fun_prop
  have hc : Continuous fun x => eval (read m r x).c u :=
    continuous_finsetSum _ (fun α _ =>
      (continuous_apply (key (.coeff α : Slot m r))).mul continuous_const)
  exact he.comp hc

lemma phase_continuousAt {x : Vec (dim m r)} (h : ∀ i, gap (time m r x i) ≠ 0) :
    ContinuousAt (phase m r) x := by
  apply (fixed_continuous m r (arg (time m r x))).continuousAt.congr
  filter_upwards [stable h] with y hy
  change fixed m r (arg (time m r x)) y = fixed m r (arg (time m r y)) y
  rw [arg,arg,hy]

def masked (m r : ℕ) (δ : ℝ) (x : Vec (dim m r)) : ℂ :=
  (mask δ (time m r x):ℂ) * phase m r x

lemma norm_masked (hd : 0 < δ) (x : Vec (dim m r)) :
    ‖masked m r δ x‖ = mask δ (time m r x) := by
  rw [masked,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (mask_nonneg hd _)]

lemma masked_continuous (m r : ℕ) (hd : 0 < δ) : Continuous (masked m r δ) := by
  have ht := (mask_continuous δ).comp (time_cont m r)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ∀ i, gap (time m r x i) ≠ 0
  · exact (Complex.continuous_ofReal.comp ht).continuousAt.mul (phase_continuousAt h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := mask_zero δ (time m r x) hi
  have hz : masked m r δ x = 0 := by simp [masked,he]
  rw [ContinuousAt,hz]
  apply squeeze_zero_norm (fun y => (norm_masked hd y).le)
  rw [← he]
  exact ht.tendsto x

lemma masked_equiv {x y : Vec (dim m r)} (h : (model m r).EquivMod x y) (δ : ℝ) :
    masked m r δ x = masked m r δ y := by
  rw [masked,masked,phase_equiv h]
  obtain ⟨k,hk,rfl⟩ := Model.equiv_iff.mp h
  obtain ⟨l,hl⟩ := integral_vec (time_integral m r hk)
  rw [time_mul,hl,mask_add]

def output (m r : ℕ) (hd : 0 < δ) : (model m r).Readout where
  toFun := Quotient.lift (fun v : (model m r).Point => masked m r δ v)
    (fun _ _ h => masked_equiv (QuotientGroup.leftRel_apply.mp h) δ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (model m r).lattice).continuous_iff.mpr
    (masked_continuous m r hd)

lemma output_project (hd : 0 < δ) (x : Vec (dim m r)) :
    output m r hd ((model m r).project x) = masked m r δ x := rfl

lemma output_unit (m r : ℕ) (hd : 0 < δ) (x : (model m r).Space) :
    ‖output m r hd x‖ ≤ 1 := by
  obtain ⟨u,rfl⟩ := (model m r).project_surjective x
  rw [output_project,norm_masked hd]
  exact mask_le hd _

lemma pure (m r : ℕ) (hd : 0 < δ) : Pure m r (output m r hd) := by
  intro c x
  obtain ⟨u,rfl⟩ := (model m r).project_surjective x
  rw [Model.leftAction_project,output_project,output_project,masked,masked,
    time_mul,time_center,zero_add,phase_center]
  ring

lemma error (hd : 0 < δ) (x : Vec (dim m r)) :
    ‖phase m r x - output m r hd ((model m r).project x)‖ = 1 - mask δ (time m r x) := by
  rw [output_project,masked,← one_sub_mul,norm_mul,phase_norm,mul_one,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (mask_le hd _))]

#print axioms masked_continuous
#print axioms pure
#print axioms error
end Cutoff

end Cyclic.Orders.Nil.Lower
end
