import SharpCoordFlatSelect
import SharpDescentFibreEnergy
import SharpGowersRadicalDefs

/-! Joint and iterated forms of the projection bridge, including the
specialization to the corrected derivative with zero gauge. -/
noncomputable section
namespace Cyclic.Sharp.Flat
open MeasureTheory Filter UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d m s r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
  (i : Primitive d s) (j : Primitive s r) {f : Ext M → ℂ}

variable {H : Torus s → Ext M → ℂ}

theorem joint_band (h : Fibre.Data H) :
    (∫ p in {p : Torus s × Ext.Dual M | j.dual (i.dual p.2.label) = 0},
      ‖Ext.hat (H p.1) p.2‖^4 ∂(haar s).prod (Ext.μ Mᵀ)) =
      ∫ t, band i j (H t) ∂haar s := by
  let S := {ξ : Ext.Dual M | j.dual (i.dual ξ.label) = 0}
  have hS : MeasurableSet S := measurable_band_set i j M
  have hT : MeasurableSet {p : Torus s × Ext.Dual M | j.dual (i.dual p.2.label) = 0} :=
    measurable_snd hS
  have hI : Integrable (fun p : Torus s × Ext.Dual M => ‖Ext.hat (H p.1) p.2‖^4)
      ((haar s).prod (Ext.μ Mᵀ)) :=
    h.density_integrable (j := AddMonoidHom.id _) measurable_id
  rw [← integral_indicator hT,integral_prod _ (hI.indicator hT)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only [band]
  rw [← integral_indicator hS]
  rfl

variable (hi : ∀ n, M *ᵥ i.iz n = 0)
include hi

theorem select_prod (h : Fibre.Data H) {n : ℕ}
    (he : eps n ≤ ∫ p in {p : Torus s × Ext.Dual M | j.dual (i.dual p.2.label) = 0},
      ‖Ext.hat (H p.1) p.2‖^4 ∂(haar s).prod (Ext.μ Mᵀ)) :
    ∃ t : Torus s, eps n ≤
      (∫ w : Torus r, square (proj i j (H (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re :=
  select_exact i j hi h (he.trans_eq (joint_band i j h))

variable {Q : Lifted.Cover d m → ℂ}

theorem select_corrected (h : Fibre.Data (Lifted.correctedK M Q (v i) 0)) {n : ℕ}
    (he : eps n ≤ ∫ t, band i j (Lifted.correctedK M Q (v i) 0 t) ∂haar s) :
    ∃ t : Torus s, eps n ≤
      (∫ w : Torus r, square (proj i j
        (Lifted.correctedK M Q (v i) 0 (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re :=
  select_exact i j hi h he

theorem select_corrected_prod (h : Fibre.Data (Lifted.correctedK M Q (v i) 0)) {n : ℕ}
    (he : eps n ≤ ∫ p in {p : Torus s × Ext.Dual M | j.dual (i.dual p.2.label) = 0},
      ‖Ext.hat (Lifted.correctedK M Q (v i) 0 p.1) p.2‖^4 ∂(haar s).prod (Ext.μ Mᵀ)) :
    ∃ t : Torus s, eps n ≤
      (∫ w : Torus r, square (proj i j
        (Lifted.correctedK M Q (v i) 0 (t + j.torus ((6 : ℕ) • w)))) ∂haar r).re :=
  select_prod i j hi h he

#print axioms square_proj
#print axioms joint_band
#print axioms select_prod
#print axioms select_corrected
#print axioms select_corrected_prod
end Cyclic.Sharp.Flat
