import SharpShortWaveShift
import SharpLinkRealization
import SharpGowersLastDefs

/-! The fibre fields used in the final Cauchy–Schwarz argument have
total energy at most one. Each individual translate preserves the
energy on the full extension. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

theorem translated_field (p : Packet G f χ U N) (hf : ∀ x, ‖f x‖ ≤ 1)
    (z : Torus s → Cover G) (hz : Measurable z) :
    Last.Field (Ext.μ (M G χ)) (fun x t => p.signal (Ext.sectionRep x + z t)) := by
  have h := p.data hf
  let F := fun x => ‖Lifted.value (M G χ) p.signal x‖^2
  let a := fun t => Ext.lift (M G χ) (z t)
  have hm : Measurable F := h.value_meas.norm.pow_const _
  have ha : Measurable a := (Ext.measurable_lift _).comp hz
  have hi := Overlap.shifted_int (ν := haar s) hm h.integrable a ha
  have he (x : Extension G χ) (t : Torus s) :
      ‖p.signal (Ext.sectionRep x + z t)‖^2 = F (x+a t) := by
    rw [h.norm_lift,map_add,Ext.lift_sectionRep]
  have he' (t) : (∫ x, F (x+a t) ∂Ext.μ (M G χ)) = ∫ x, F x ∂Ext.μ (M G χ) := by
    simp_rw [add_comm _ (a t)]
    exact integral_add_left_eq_self F _
  refine ⟨p.signal_meas.comp (((Ext.measurable_sectionRep _).comp measurable_fst).add
    (hz.comp measurable_snd)),fun _ _ => h.one _,?_,?_⟩
  · simp_rw [he]
    exact hi.integral_prod_right
  · simp_rw [he]
    have ht : Integrable (Function.uncurry fun t x => F (x+a t))
        ((haar s).prod (Ext.μ (M G χ))) := hi
    rw [← integral_integral_swap ht]
    simp only [he',integral_const,probReal_univ,one_smul]
    exact h.mass

theorem track_field (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (hf : ∀ x, ‖f x‖ ≤ 1) : Last.Field (Ext.μ (M G χ)) (p.track i) :=
  p.translated_field hf _ (slide_meas i)

theorem offset_field (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (j : Primitive s r) (t : Torus s) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Last.Field (Ext.μ (M G χ)) (p.offset i j t) := by
  have he : p.offset i j t = fun x v =>
      p.signal (Ext.sectionRep x + (Sharp.Flat.v i t + slide G (i.comp j) v)) := by
    funext x v
    rw [offset,add_assoc]
  rw [he]
  exact p.translated_field hf _ (measurable_const.add (slide_meas _))

theorem Flat.offset_power (h : p.Flat i) (j : Primitive s r) (t : Torus s)
    (x : Extension G χ) (k : Z r) :
    Last.power (p.offset i j t) x k =
      Last.power (p.track (i.comp j)) (x+Ext.lift (M G χ) (Sharp.Flat.v i t)) k := by
  rw [Last.power,Last.power,h.offset_coeff_norm]

#print axioms track_field
#print axioms offset_field
#print axioms Flat.offset_power
end Cyclic.Sharp.Vertical.Packet
end
