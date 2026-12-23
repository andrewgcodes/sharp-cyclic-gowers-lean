import SharpShortTwistCut
import SharpShortTwistFace

/-! Signed base mass survives passage to a finite label palette and
an active box. Reflections then supply internal four-cubes, from which
we recover the three-cube hypothesis of the thickening theorem. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset
open scoped Classical ENNReal
set_option autoImplicit false
variable {d m n r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
    {D : Set (Ext M)} {f : Ext M → ℂ} {T : Star.Param (Ext M) → ℂ}

lemma signed_count (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (ht : Star.Base (Ext.μ M) (Star.square f)) (hT : Reflect.Phase T)
    (hD : MeasurableSet D) (hfin : Ext.μ M D ≠ ∞)
    (hvol : (Ext.μ M).real D ≤ (2:ℝ)^(16*n))
    (hsigned : eps (31*n) ≤ Star.signed (Ext.μ M) (Reflect.integrand T (Reflect.same f)) D) :
    eps (512*n) ≤ count M D := by
  have hc := (Reflect.consequences hT hf hu ht hD (eps_positive _).le hsigned).1
  have h := discard_direction hD hfin (pow_nonneg (eps_positive _).le _) hc
  have hn : 0 ≤ count M D := measureReal_nonneg
  have he : eps (512*n) = eps (31*n)^16 * eps (16*n) := by
    rw [← Star.eps_multiple,← Star.eps_product]
    congr 1
    omega
  rw [he]
  refine (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hvol hn))
    (eps_positive _).le).trans_eq ?_
  rw [mul_assoc,eps,mul_one_div,div_self (by positivity),mul_one]

theorem twisted_input_explicit (hn : 2 ≤ n) (hr : r ≤ n)
    (hf : Measurable f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hs : ∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2))
    (hle : ∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1)
    (ht : Star.Base (Ext.μ M) (Star.square f)) (hT : Reflect.Phase T)
    (hmix : eps n ≤ (Reflect.mixed (Ext.μ M) T (Reflect.same f)).re) :
    ∃ D : Set (Ext M), MeasurableSet D ∧ (Ext.label '' D).Finite ∧
      Size (16*n) D ∧ Narrow D r ∧ eps (512*n) ≤ count M D ∧
      ∀ B ⊆ D, MeasurableSet B → eps (18*n)*(Ext.μ M).real B ≤
        Star.signed (Ext.μ M) (Reflect.integrand T (Reflect.same f)) B := by
  have hp := Star.base_power hf hu ht
  have hmask : Reflect.Masked (Star.power f) (Reflect.same f) := by
    refine ⟨fun _ => hf,fun v x => ?_⟩
    rw [Star.power,← Real.rpow_mul (norm_nonneg _),show (16/5:ℝ)*(5/16) = 1 by norm_num,
      Real.rpow_one]
    exact le_rfl
  obtain ⟨E,hE,_,hamp,_,hv,hup,hsign⟩ :=
    Star.amplitude hn hf hu ht (Reflect.integrand_measurable hT hmask)
      (Filter.Eventually.of_forall (Reflect.integrand_bound hT hp.nn hmask)) hmix
  obtain ⟨A,hAE,hA,hL,hvA⟩ := cut_labels hE hv
  obtain ⟨D,hDA,hD,hN,hvD⟩ := cut_box hA hvA r
  have hDE := hDA.trans hAE
  have hl := hL.subset (Set.image_mono hDA)
  have hsize := cut_size hl hs hle (fun x hx => hamp x (hDE hx))
  rw [show 8*n*2 = 16*n by omega] at hsize
  refine ⟨D,hD,hl,hsize,hN,?_,fun B hb => hsign B (hb.trans hDE)⟩
  have hvol := (measure_mono hDE).trans hup
  have hfin := hvol.trans_lt ENNReal.ofReal_lt_top
  refine signed_count hf hu ht hT hD hfin.ne ?_ ?_
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · have hv' := (eps_antitone (show 8*n+1+4*r ≤ 13*n by omega)).trans hvD
    rw [show 31*n = 18*n+13*n by omega,Star.eps_product]
    exact (mul_le_mul_of_nonneg_left hv' (eps_positive _).le).trans (hsign D hDE hD)

theorem twisted_input : InputStatement := by
  refine ⟨512,by decide,?_⟩
  intro d m n r M f T hn hr _ hf hu hs hle ht hT hmix
  obtain ⟨D,hD,hl,hsize,hN,hcount,hB⟩ := twisted_input_explicit hn hr hf hu hs hle ht hT hmix
  refine ⟨D,hD,hl,fun a => (hsize a).trans
    (pow_le_pow_right₀ (by decide) (by omega)),hN,hcount,?_⟩
  intro B hb h
  exact (mul_le_mul_of_nonneg_right (eps_antitone (by omega : 18*n ≤ 512*n))
    measureReal_nonneg).trans (hB B hb h)

#print axioms signed_count
#print axioms twisted_input_explicit
#print axioms twisted_input
end Cyclic.Sharp.Thick
end
