import SharpControlAverage
import SharpCoordFlatDefs
import SharpGowersRadical

/-! Two real-cover sections along the same primitive subtorus.
The offset is applied before choosing a representative in the fibre. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

def track (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (x : Extension G χ) (v : Torus s) :=
  p.signal (Ext.sectionRep x + slide G i v)

def offset (p : Packet G f χ U N) (i : Primitive (count G 1) s) (j : Primitive s r)
    (t : Torus s) (x : Extension G χ) (v : Torus r) :=
  p.signal (Ext.sectionRep x + Sharp.Flat.v i t + slide G (i.comp j) v)

theorem track_meas (p : Packet G f χ U N) (i : Primitive (count G 1) s) :
    Measurable (Function.uncurry (p.track i)) :=
  p.signal_meas.comp (((Ext.measurable_sectionRep _).comp measurable_fst).add
    ((slide_meas i).comp measurable_snd))

theorem offset_meas (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (j : Primitive s r) (t : Torus s) : Measurable (Function.uncurry (p.offset i j t)) :=
  p.signal_meas.comp ((((Ext.measurable_sectionRep _).comp measurable_fst).add_const
    (Sharp.Flat.v i t)).add ((slide_meas (i.comp j)).comp measurable_snd))

theorem track_bound (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : Extension G χ) (v : Torus s) : ‖p.track i x v‖ ≤ 1 :=
  p.signal_bound hf _

theorem offset_bound (p : Packet G f χ U N) (i : Primitive (count G 1) s)
    (j : Primitive s r) (t : Torus s) (hf : ∀ x, ‖f x‖ ≤ 1)
    (x : Extension G χ) (v : Torus r) : ‖p.offset i j t x v‖ ≤ 1 :=
  p.signal_bound hf _

lemma slide_ext (i : Primitive (count G 1) s) (j : Primitive s r) (v : Torus r) :
    Sharp.Flat.J (M G χ) i j v = Ext.lift (M G χ) (slide G (i.comp j) v) := by
  rw [Sharp.Flat.J,slide,← Nat.cast_smul_eq_nsmul ℝ (6:ℕ)]
  norm_num

#print axioms track_meas
#print axioms offset_meas
end Cyclic.Sharp.Vertical.Packet
end
