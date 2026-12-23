import SharpPartnersCutCentre
import SharpPartnersCutAmplitude

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal
namespace Cyclic.Sharp.Star
open Euclid (Four Three Coupling omit1 omit2 omit3 omit4)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant] {p t : G → ℝ}
  {I : Param G → ℂ} {n : ℕ} {S D : Set G}

variable {F : G → ℂ}

omit [MeasurableAdd₂ G] [MeasurableNeg G] [m.IsAddLeftInvariant] [AddCommGroup G] in
theorem subset_signed (hn : 2 ≤ n) (ht : Base m (square F)) (hi : Integrable I (law m))
    (hs : MeasurableSet S) (h : S ⊆ level m (square F) I n)
    (hl : ∀ x ∈ S, eps (8*n) ≤ ‖F x‖) :
    eps (18*n)*m.real S ≤ signed m I S := by
  have hfin := (mass_min ht hl).trans_lt ENNReal.ofReal_lt_top
  have h₁ : eps (16*n) * m.real S ≤ ∫ x in S, square F x ∂m := by
    have h₂ := setIntegral_mono_on (integrableOn_const hfin.ne (C := eps (16*n)))
      ht.integrable.integrableOn hs (fun x hx => by
        rw [show 16*n = 8*n*2 by ring,eps_multiple]
        exact pow_le_pow_left₀ (eps_nonneg _) (hl x hx) _)
    rwa [setIntegral_const,smul_eq_mul,mul_comm] at h₂
  apply le_trans _ (signed_lower ht hi h hs)
  have hcost := antitone_eps (by omega : n+1+16*n ≤ 18*n)
  rw [eps_product] at hcost
  apply (mul_le_mul_of_nonneg_right hcost measureReal_nonneg).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ (eps_nonneg _)

lemma retained_volume (hn : 2 ≤ n) (hp : Base m (power F)) (hu : ∀ x, ‖F x‖ ≤ 1)
    (ht : Base m (square F)) (hI : Measurable I) (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound (power F) z)
    (hD : MeasurableSet D) (h : eps (n+2) ≤ signed m I D)
    (hl : ∀ x ∈ D, eps (8*n) ≤ ‖F x‖) : eps (8*n) ≤ m.real D := by
  have hv := (h.trans (signed_le m I D)).trans (deletion hp (norm_ok hI hb) hD)
  have hn₀ : 0 ≤ ∫ x in D, power F x ∂m := integral_nonneg hp.nn
  have hn₁ : (∫ x in D, power F x ∂m) ≤ 1 :=
    (setIntegral_le_integral hp.integrable (ae_of_all _ hp.nn)).trans hp.subprob
  have hfin := (mass_min ht hl).trans_lt ENNReal.ofReal_lt_top
  have hv' := pow_le_pow_left₀ (eps_nonneg _) hv 4
  rw [← eps_multiple,← Real.rpow_mul_natCast hn₀] at hv'
  apply ((antitone_eps (by omega : (n+2)*4 ≤ 8*n)).trans hv').trans
  apply (Real.rpow_le_self_of_le_one hn₀ hn₁ (by norm_num : 1 ≤ (5/16:ℝ)*(4:ℕ))).trans
  have hle (x) : power F x ≤ 1 :=
    (power_le hu _).trans ((pow_le_pow_left₀ (norm_nonneg _) (hu _) 2).trans_eq (one_pow _))
  have hμ := setIntegral_mono_on hp.integrable.integrableOn
    (integrableOn_const hfin.ne (C := (1:ℝ))) hD (fun x _ => hle x)
  rwa [setIntegral_const,smul_eq_mul,mul_one] at hμ

/-- Base selection for restriction to central directions. The level set
uses the square density, while removal of small amplitudes is charged
using the 16/5 density. -/
theorem amplitude (hn : 2 ≤ n) (hF : Measurable F) (hu : ∀ x, ‖F x‖ ≤ 1)
    (ht : Base m (square F)) (hI : Measurable I)
    (hb : ∀ᵐ z ∂law m, ‖I z‖ ≤ bound (power F) z)
    (he : eps n ≤ (∫ z, I z ∂law m).re) :
    ∃ D : Set G, MeasurableSet D ∧ D ⊆ level m (square F) I n ∧
      (∀ x ∈ D, eps (8*n) ≤ ‖F x‖) ∧ eps (n+2) ≤ signed m I D ∧
      eps (8*n) ≤ m.real D ∧ m D ≤ ENNReal.ofReal ((2:ℝ)^(16*n)) ∧
      ∀ S ⊆ D, MeasurableSet S → eps (18*n)*m.real S ≤ signed m I S := by
  have hp := base_power hF hu ht
  have hi := signed_integrable hp hI hb
  let S := {x | eps (8*n) ≤ ‖F x‖}
  let D := level m (square F) I n ∩ S
  have hs : MeasurableSet S := measurableSet_le measurable_const hF.norm
  have hm := measurable_level ht hI n
  have hd : MeasurableSet D := hm.inter hs
  have hl (x) (hx : x ∈ D) : eps (8*n) ≤ ‖F x‖ := hx.2
  have h : eps (n+2) ≤ signed m I D := by
    have h₀ := (level_mass ht hI hi he).trans (signed_cut hp hI hb hs hm)
    have h₁ := low_mass hp ht (eps_nonneg (8*n)) (hm.diff hs) (fun x hx =>
      (not_le.mp (show ¬eps (8*n) ≤ ‖F x‖ from hx.2)).le)
    rw [eps_cut] at h₁
    have h₂ := h₁.trans (antitone_eps (by omega : n+2 ≤ 3*n))
    unfold D
    linarith only [h₀,h₂,half_next (n+1)]
  exact ⟨D,hd,fun _ hx => hx.1,hl,h,retained_volume hn hp hu ht hI hb hd h hl,mass_min ht hl,
    fun _ hS hs => subset_signed hn ht hi hs (fun _ hx => (hS hx).1) (fun x hx => hl x (hS hx))⟩

#print axioms centre
#print axioms amplitude

end Cyclic.Sharp.Star
end
