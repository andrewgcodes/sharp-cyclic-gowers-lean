import SharpDescentFibreSquare
import SharpDescentFibreGlue

/-! Separate the four independent label sums into slots. The frequency
at the base is the negative sum of the other three in the actual dual
extension. The only direction-dependent amplitude is independent of z. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory Finset
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false

variable {d m t : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}
    {q : TorusPair d → Ext M × Ext M}

def opposite (M : Mat d m) (u : Aux m) : Ext.Dual M :=
  -(freq M u.1 + freq M u.2.1 + freq M u.2.2)

def twist (u : Aux m) (q : Ext M × Ext M) : ℂ :=
  Ext.char (freq M u.1) (-q.1) * Ext.char (freq M u.2.1) (-q.2) *
    Ext.char (freq M u.2.2) (-(q.1+q.2))

def slots (H : Torus t → Ext M → ℂ) (u : Aux m) (z : Torus t) (w : Gowers.Slots 2)
    (a : Torus d) : ℂ :=
  if w = ∅ then packet H z (opposite M u) a
  else if w = {0} then packet (barred H) z (freq M u.1) a
  else if w = {1} then packet (barred H) z (freq M u.2.1) a
  else packet H z (freq M u.2.2) a

lemma opposite_meas (M : Mat d m) : Measurable (opposite M) :=
  ((((freq_meas M).comp measurable_fst).add ((freq_meas M).comp measurable_snd.fst)).add
    ((freq_meas M).comp measurable_snd.snd)).neg

lemma char_meas {X : Type} [MeasurableSpace X] {u : X → Torus m} {x : X → Ext M}
    (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun t => Ext.char (freq M (u t)) (x t)) :=
  (Ext.measurable_char M).comp (f := fun t => (freq M (u t),x t))
    (((freq_meas M).comp hu).prodMk hx)

lemma twist_meas (hq : Measurable q) :
    Measurable (Function.uncurry (fun (u : Aux m) a => twist u (q a))) := by
  have h₁ : Measurable (fun p : Aux m × TorusPair d => (q p.2).1) :=
    hq.fst.comp measurable_snd
  have h₂ : Measurable (fun p : Aux m × TorusPair d => (q p.2).2) :=
    hq.snd.comp measurable_snd
  exact ((char_meas measurable_fst.fst h₁.neg).mul
    (char_meas measurable_fst.snd.fst h₂.neg)).mul
      (char_meas measurable_fst.snd.snd (h₁.add h₂).neg)

lemma twist_unit (u : Aux m) (q : Ext M × Ext M) : ‖twist u q‖ = 1 := by
  simp [twist]

lemma Data.slots_meas (h : Data H) (w : Gowers.Slots 2) :
    Measurable (fun p : Aux m × Torus t × Torus d => slots H p.1 p.2.1 w p.2.2) := by
  unfold slots
  split
  · exact h.packet_meas measurable_snd.fst ((opposite_meas M).comp measurable_fst)
      measurable_snd.snd
  split
  · exact h.barred.packet_meas measurable_snd.fst ((freq_meas M).comp measurable_fst.fst)
      measurable_snd.snd
  split
  · exact h.barred.packet_meas measurable_snd.fst ((freq_meas M).comp measurable_fst.snd.fst)
      measurable_snd.snd
  · exact h.packet_meas measurable_snd.fst ((freq_meas M).comp measurable_fst.snd.snd)
      measurable_snd.snd

lemma Data.slots_unit (h : Data H) (u : Aux m) (z : Torus t) (w : Gowers.Slots 2)
    (x : Torus d) : ‖slots H u z w x‖ ≤ 1 := by
  unfold slots
  split_ifs
  · exact h.packet_bound _ _ _
  · exact h.barred.packet_bound _ _ _
  · exact h.barred.packet_bound _ _ _
  · exact h.packet_bound _ _ _

lemma four_slots (H : Torus t → Ext M → ℂ) (u : Aux m) (z : Torus t)
    (a : TorusPair d) (x : Torus d) :
    slotProduct (slots H u) z a x =
      packet H z (opposite M u) x *
        (packet (barred H) z (freq M u.1) (x+a 0) *
        (packet (barred H) z (freq M u.2.1) (x+a 1) *
          packet H z (freq M u.2.2) (x+(a 0+a 1)))) := by
  have hu : (univ : Finset (Gowers.Slots 2)) = {∅,{0},{1},{0,1}} := by decide
  rw [slotProduct,hu,prod_insert (by decide),prod_insert (by decide),
    prod_insert (by decide),prod_singleton]
  simp [slots,Gowers.dot,show ({0,1} : Gowers.Slots 2) ≠ {0} by decide]

#print axioms Data.slots_meas
#print axioms four_slots

end Cyclic.Sharp.Fibre
