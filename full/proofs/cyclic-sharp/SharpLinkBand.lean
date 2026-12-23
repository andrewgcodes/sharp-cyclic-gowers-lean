import SharpLinkObstruction
import SharpShortWaveBand
import SharpControlFinish

/-! On a flat subgroup the second extension maps to the discrete
horizontal dual. Capture there retains the fourth moment itself. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory Coord UnitAddTorus
open scoped Classical Matrix
set_option autoImplicit false

variable {d N n s : ℕ} {G : Model d} {f : Regular.Readout G} {χ : Z (count G 3)}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

theorem split_dual_zero {W : Finset (Z s)} (u : Split (Split.freq W))
    {w : Z s} (hw : w ∈ W) : (Primitive.ofSplit u).dual w = 0 := by
  have he (x) : mFourier ((Primitive.ofSplit u).dual w) x = 1 := by
    rw [Primitive.dual_char,Primitive.ofSplit_torus]
    exact u.kills hw x
  have hi := torus_integral_char ((Primitive.ofSplit u).dual w)
  simp_rw [he] at hi
  by_contra hn
  simp [hn] at hi

theorem Flat.skew_zero (h : p.Flat i) : skewMatrix G χ p.origin i h.passive = 0 := by
  ext a b
  apply Int.cast_injective (α := ℝ)
  rw [skew_entry,Matrix.zero_apply,Int.cast_zero]
  exact h.obstruction_vanish _ (flat_mem i _) _

theorem Flat.discrete (h : p.Flat i) (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    (he : eps n ≤ p.moment i) :
    ∃ W : Finset (Z s), rank W ≤ 4567104*n ∧
      eps (4567104*n) ≤ ∫ z, ∫ ξ in {ξ : Ext.Dual (M G χ) | i.dual ξ.label ∈ W},
        ‖Ext.hat (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0 z) ξ‖^4
          ∂Ext.μ (M G χ)ᵀ ∂haar s := by
  obtain ⟨_,H⟩ := Lifted.E2.capture
  have hi : p.Good i := ⟨h.passive,h.middle⟩
  obtain ⟨τ,g,hm,_,hg,hτ,hper⟩ := signal_cocycle G χ U p i hi.radical h.passive
  obtain ⟨W,hr,ht⟩ := (H hn (p.data hf) (hi.gauge hf) hper he).2 g hm
    (fun z => by rw [hτ,h.skew_zero,neg_zero,Matrix.zero_mulVec])
  simp only [hg,h.wave_gauge_zero] at ht
  exact ⟨W,hr,ht⟩

theorem Flat.wave (h : p.Flat i) (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    (he : eps n ≤ p.moment i) :
    ∃ (r : ℕ) (j : Primitive s r) (t : Torus s), Nil.codim j.K ≤ 4567104*n ∧
      eps (4567104*n) ≤ (∫ w, Sharp.Flat.square
        (Last.wave (p.track (i.comp j)) (p.offset i j t) w) ∂haar r).re := by
  obtain ⟨W,hw,ht⟩ := h.discrete hf hn he
  let u := Split.choose (Split.freq W)
  let j := Primitive.ofSplit u
  let H := Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0
  have hH : Fibre.Data H := h.wave_fibre_data hf
  have hb : eps (4567104*n) ≤ ∫ t, Sharp.Flat.band i j (H t) ∂haar s := by
    refine ht.trans (integral_mono_of_nonneg (ae_of_all _ (fun _ =>
      integral_nonneg (fun _ => by positivity))) (Sharp.Flat.band_integrable i j hH) ?_)
    refine ae_of_all _ fun z => ?_
    exact setIntegral_mono_set (Ext.hat_fourth_integrable (hH.section_meas z)
      (hH.integrable z) (hH.unit z)).integrableOn
      (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hξ => split_dual_zero u hξ)
  obtain ⟨t,hv⟩ := h.wave_band hf j hb
  exact ⟨_,j,t,(Primitive.split_codim u).le.trans hw,hv⟩

#print axioms Flat.discrete
#print axioms Flat.wave
end Cyclic.Sharp.Vertical.Packet
end
