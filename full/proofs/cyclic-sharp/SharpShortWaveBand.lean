import SharpShortWave
import SharpLinkRadical
import SharpCoordFlat

/-! A lower bound on the flat frequency band transfers to a wave test
at some offset without any further loss. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}
variable {n : ℕ}

namespace Flat
variable (h : p.Flat i)
include h

lemma wave_gauge_zero :
    Lifted.E2.β (m := count G 2) i (gaugeForm G χ U p.origin) = 0 := by
  funext z x
  rw [Lifted.E2.β,gaugeForm_apply,h.obstruction_vanish _ (flat_mem i _),
    h.obstruction_vanish _ (flat_mem i _),zero_div,add_zero]
  rfl

theorem wave_fibre_data (hf : ∀ x, ‖f x‖ ≤ 1) :
    Fibre.Data (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0) := by
  have hgood : p.Good i := ⟨h.passive,h.middle⟩
  have hg := hgood.gauge hf
  rw [h.wave_gauge_zero] at hg
  exact (hgood.radial hf).fibreData hg (p.fibre hf)

theorem wave_band (hf : ∀ x, ‖f x‖ ≤ 1) (j : Primitive s r)
    (he : eps n ≤ ∫ t, Sharp.Flat.band i j
      (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 t) ∂haar s) :
    ∃ t : Torus s, eps n ≤ (∫ w, Sharp.Flat.square
      (Last.wave (p.track (i.comp j)) (p.offset i j t) w) ∂haar r).re := by
  obtain ⟨t,ht⟩ := Sharp.Flat.select_corrected i j (primitive_period G χ i h.passive)
    (h.wave_fibre_data hf) he
  exact ⟨t,h.wave_lower j t ht⟩

theorem wave_band_prod (hf : ∀ x, ‖f x‖ ≤ 1) (j : Primitive s r)
    (he : eps n ≤ ∫ u in {u : Torus s × Ext.Dual (M G χ) | j.dual (i.dual u.2.label) = 0},
      ‖Ext.hat (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 u.1) u.2‖^4
        ∂(haar s).prod (Ext.μ (M G χ)ᵀ)) :
    ∃ t : Torus s, eps n ≤ (∫ w, Sharp.Flat.square
      (Last.wave (p.track (i.comp j)) (p.offset i j t) w) ∂haar r).re := by
  obtain ⟨t,ht⟩ := Sharp.Flat.select_corrected_prod i j (primitive_period G χ i h.passive)
    (h.wave_fibre_data hf) he
  exact ⟨t,h.wave_lower j t ht⟩

end Flat
#print axioms Flat.wave_fibre_data
#print axioms Flat.wave_band
#print axioms Flat.wave_band_prod
end Cyclic.Sharp.Vertical.Packet
end
