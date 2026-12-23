import SharpShortWaveField
import SharpCoordFlatChar

/-! On the real cover the wave is a projected derivative multiplied
by a single affine phase. The carry is computed at the offset and is
independent of the integration variable. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open MeasureTheory UnitAddTorus Coord
open scoped Classical Matrix ComplexConjugate ENNReal
set_option autoImplicit false
variable {d N s r : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Regular.Readout G}
  {U : Split (M G χ)} {p : Packet G f χ U N} {i : Primitive (count G 1) s}

def correction (j : Primitive s r) (t : Torus s) (w : Torus r) : Z s :=
  Ext.floorTuple (Ext.rep t + j.re ((6:ℝ) • Ext.rep w))

lemma correction_eq (i : Primitive (count G 1) s) (j : Primitive s r) (t : Torus s)
    (w : Torus r) :
    Sharp.Flat.v i t + slide G (i.comp j) w =
      Sharp.Flat.v i (t+j.torus ((6:ℕ) • w)) + (i.re (realZ (correction j t w)),0) := by
  have he := Split.split_rep (Ext.rep t + j.re ((6:ℝ) • Ext.rep w))
  have h6 : (6:ℝ) • Ext.rep w = (6:ℕ) • Ext.rep w := by
    rw [← Nat.cast_smul_eq_nsmul ℝ (6:ℕ)]; norm_num
  have ht : Ext.torus (Ext.rep t + j.re ((6:ℝ) • Ext.rep w)) = t+j.torus ((6:ℕ) • w) := by
    rw [Ext.torus_add,Ext.torus_rep,← j.torus_real,h6,Sharp.Flat.torus_nsmul,Ext.torus_rep]
  rw [ht] at he
  simp only [Sharp.Flat.v,slide,Primitive.comp_re,Prod.mk_add_mk,← map_add]
  exact congrArg (fun z => (i.re z,(0 : MidFreq G))) he.symm

lemma slide_add (i : Primitive (count G 1) s) (j : Primitive s r) (v w : Torus r) :
    slide G (i.comp j) v + slide G (i.comp j) w =
      slide G (i.comp j) (v+w) + (i.re ((6:ℝ) • realZ (j.iz (Ext.carry v w))),0) := by
  have he : Ext.rep v + Ext.rep w = Ext.rep (v+w) + realZ (Ext.carry v w) := by
    funext a
    simp only [Pi.add_apply,realZ,Ext.carry_eq]
    ring
  simp only [slide,Primitive.comp_re,Prod.mk_add_mk]
  conv_lhs => rw [← map_add,← map_add,← smul_add,he,smul_add,map_add,map_add]
  rw [map_smul j.re (6:ℝ) (realZ _),j.cast]

namespace Flat
variable (h : p.Flat i)
include h

lemma wave_representative (j : Primitive s r) (t : Torus s) (v w : Torus r)
    (x : Cover G) :
    p.track (i.comp j) (Ext.lift (M G χ) x) v *
        conj (p.offset i j t (Ext.lift (M G χ) x) (v+w)) =
      p.signal (x+slide G (i.comp j) v) *
        conj (p.signal (x + Sharp.Flat.v i t + slide G (i.comp j) (v+w))) := by
  let b := fun u : Torus r => j.re ((6:ℝ) • Ext.rep u)
  have hs := h.section_pair (Ext.lift_sectionRep (Ext.lift (M G χ) x)) (b v)
    (Ext.rep t + b (v+w))
  rw [map_add i.re (Ext.rep t)] at hs
  have he (y : Cover G) : y + (i.re (Ext.rep t) + i.re (b (v+w)),0) =
      y + Sharp.Flat.v i t + slide G (i.comp j) (v+w) := by
    rw [add_assoc y (Sharp.Flat.v i t)]
    apply congrArg (y + ·)
    rw [Sharp.Flat.v,slide,Prod.mk_add_mk,add_zero]
    rfl
  rw [he,he] at hs
  exact hs

lemma corrected_offset (j : Primitive s r) (t : Torus s) (v w : Torus r)
    (x : Cover G) :
    p.signal (x + Sharp.Flat.v i t + slide G (i.comp j) (v+w)) =
      turn G χ (i.iz (correction j t w)) x *
        p.signal (x + slide G (i.comp j) v + Sharp.Flat.v i (t+j.torus ((6:ℕ) • w))) := by
  have he : p.signal (x + Sharp.Flat.v i t + slide G (i.comp j) (v+w)) =
      p.signal (x + Sharp.Flat.v i t + (slide G (i.comp j) v + slide G (i.comp j) w)) := by
    rw [slide_add,← add_assoc,h.six_period]
  rw [he,← add_assoc,add_right_comm x (Sharp.Flat.v i t),add_assoc,correction_eq,
    ← add_assoc,h.flat_period]
  simp only [turn,Prod.snd_add,slide,Sharp.Flat.v,add_zero]

theorem wave_lift (j : Primitive s r) (t : Torus s) (w : Torus r) (x : Cover G) :
    Last.wave (p.track (i.comp j)) (p.offset i j t) w (Ext.lift (M G χ) x) =
      conj (turn G χ (i.iz (correction j t w)) x) *
        Sharp.Flat.proj i j (Lifted.correctedK (M G χ) p.signal (Sharp.Flat.v i) 0
          (t+j.torus ((6:ℕ) • w))) (Ext.lift (M G χ) x) := by
  rw [Last.wave,Sharp.Flat.proj,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [h.wave_representative,h.corrected_offset,map_mul,slide_ext,← map_add,h.corrected_lift,
    mul_left_comm]

end Flat
#print axioms Flat.wave_representative
#print axioms Flat.corrected_offset
#print axioms Flat.wave_lift
end Cyclic.Sharp.Vertical.Packet
end
