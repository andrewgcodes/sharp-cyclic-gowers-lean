import SharpShortTwist
import SharpNetworkTransportLaw

/-! The active estimate with a free choice of the passive directions.
We retain the pointwise shift bound in order to transport it through a
change of coordinates before disintegrating into fibres. -/

noncomputable section
namespace Cyclic.Sharp.Thick.Transport
open Finset MeasureTheory Split Ext
open scoped Classical Matrix ENNReal
set_option autoImplicit false
variable {d m r s : ℕ} {M N : Matrix (Fin m) (Fin d) ℤ}

open UnitAddTorus

def Selected (k : ℕ) (f : Ext M → ℂ) (T : Star.Param (Ext M) → ℂ) (B : Set (Ext M)) : Prop :=
  MeasurableSet B ∧ μ M B ≠ ∞ ∧ eps k ≤ (μ M).real B ∧ (μ M).real B ≤ (2:ℝ)^k ∧
    eps k ≤ Star.signed (μ M) (Reflect.integrand T (Reflect.same f)) B

lemma Selected.pullback {k j : ℕ} {f : Ext M → ℂ} {T : Star.Param (Ext M) → ℂ}
    (e : Ext M ≃+ Ext N) (h : MeasurePreserving e (μ M) (μ N))
    (h' : MeasurePreserving e.symm (μ N) (μ M)) {B : Set (Ext N)}
    (hb : Selected k (f ∘ e.symm) (T ∘ args e.symm) B) (hk : k ≤ j) :
    Selected j f T (e ⁻¹' B) := by
  obtain ⟨hB,hfin,hlo,hhi,hsg⟩ := hb
  have he := h.measureReal_preimage hB.nullMeasurableSet
  rw [signed_comp e.symm h' h f T hB] at hsg
  refine ⟨h.measurable hB,(h.measure_preimage hB.nullMeasurableSet).trans_ne hfin,?_,?_,
    (eps_antitone hk).trans hsg⟩
  · exact ((eps_antitone hk).trans hlo).trans_eq he.symm
  · exact he.trans_le (hhi.trans (pow_le_pow_right₀ (by norm_num) hk))

theorem active_selected :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d m n r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
      (f : Ext M → ℂ) (T : Star.Param (Ext M) → ℂ),
    2 ≤ n → r ≤ n → Active M r → Measurable f → (∀ x, ‖f x‖ ≤ 1) →
    (∀ a, Summable (fun l => ‖f (Ext.mk M a l)‖^2)) →
    (∀ a, (∑' l, ‖f (Ext.mk M a l)‖^2) ≤ 1) →
    Star.Base (μ M) (Star.square f) → Reflect.Phase T →
    eps n ≤ (Reflect.mixed (μ M) T (Reflect.same f)).re →
    ∃ W : Finset (Z d), rank W ≤ C*n ∧
      ∀ {s : ℕ} (ι : Torus s →+ Torus d), Measurable ι →
        (∀ t i, i.val < r → ι t i = 0) → (∀ w ∈ W, ∀ t, mFourier w (ι t) = 1) →
        ∃ B, Selected (C*n) f T B ∧
          ∀ x ∈ B, eps (C*n) ≤ (haar s).real {t | x + Ext.mk M (ι t) 0 ∈ B} := by
  obtain ⟨a,ha,H⟩ := twisted_input
  obtain ⟨c,_,P⟩ := active
  refine ⟨a+c*a,by omega,?_⟩
  intro d m n r M f T hn hr hM hf hu hs hle ht hT hmix
  obtain ⟨D,hD,hl,hsize,hN,hcount,hsg⟩ := H M f T hn hr hM hf hu hs hle ht hT hmix
  have hn' : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨W,hrank,hW⟩ := P M D hn' hD hl hsize hM hN hcount
  have he : (a+c*a)*n = a*n+c*(a*n) := by rw [add_mul,mul_assoc]
  have h₁ : c*(a*n) ≤ (a+c*a)*n := by rw [he]; omega
  have h₂ : a*n ≤ (a+c*a)*n := by rw [he]; omega
  refine ⟨W,hrank.trans h₁,?_⟩
  intro s ι hi hz hw
  obtain ⟨B,hBD,hB,hlo,hth⟩ := hW ι hi hz hw
  have h : Supported D hl.toFinset := fun x hx => hl.mem_toFinset.mpr ⟨x,hx,rfl⟩
  refine ⟨B,⟨hB,ne_top_of_le_ne_top (finite_measure h) (measure_mono hBD),
    (eps_antitone h₁).trans hlo,?_,?_⟩,fun x hx => (eps_antitone h₁).trans (hth x hx)⟩
  · exact (measureReal_mono hBD (finite_measure h)).trans
      ((measure_bound hD h hsize).trans (pow_le_pow_right₀ (by norm_num) h₂))
  · rw [he,Star.eps_product]
    exact (mul_le_mul_of_nonneg_left hlo (eps_positive _).le).trans (hsg B hBD hB)

#print axioms Selected.pullback
#print axioms active_selected
end Cyclic.Sharp.Thick.Transport
end
