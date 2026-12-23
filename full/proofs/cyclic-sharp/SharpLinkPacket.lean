import SharpCoordConditional
import SharpDenomVertical
import SharpDenomGaugeDefs
import SharpDenomNilCentre

/-! From a large Haar four-cube average to a common low-rank family of
actual label differences, retaining a signed contribution on the active factor. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open MeasureTheory Coord Module
open scoped Classical
set_option autoImplicit false

variable {d n : ℕ} (G : Model d) (f : Regular.Readout G) (χ : Z (count G 3))
  (U : Split (M G χ))

def activeMask (D : Set (Ext U.active)) : Set (Extension G χ) :=
  {x | (U.extEquiv x).1 ∈ D}

theorem activeMask_measurable {D : Set (Ext U.active)} (hD : MeasurableSet D) :
    MeasurableSet (activeMask G χ U D) := (measurable_fst.comp U.measurable_extEquiv) hD

/-- A collection of labels equipped with the rank bounds needed to
construct the passive quotient. -/
structure Packet (N : ℕ) where
  cut : Set (Ext U.active)
  meas : MeasurableSet cut
  origin : MidFreq G
  span : Submodule ℚ (LabelQ G)
  basis : Nil.FinBasis span
  active : (M G χ).rank ≤ N
  size : finrank ℚ span ≤ N
  contains : (Mrat G χ).range ≤ span
  support : ∀ x ∈ cut, coset G span origin x.label
  ranks : ∀ i, Nil.rankOn (Mrat G χ).ker (form G (basis i).val) ≤ N
  signed : eps N ≤ Star.signed (Ext.μ U.active) (Mode.I G f χ U) cut

theorem packet_of_labels {D : Set (Ext U.active)} (hD : MeasurableSet D)
    {L : Submodule ℚ (LabelQ G)} (hL : Ext.columnSpace U.active ≤ L)
    {a b : ℕ} (hd : finrank ℚ L ≤ a*n) (η : Ext U.active)
    (hs : ∀ x ∈ D, Nil.rankOn (Mrat G χ).ker
      (form G (rat x.label - rat η.label)) ≤ b*n ∧ rat x.label ∈ L)
    (hne : D.Nonempty) (he : eps ((a+4)*n) ≤ Star.signed (Ext.μ U.active) (Mode.I G f χ U) D) :
    Nonempty (Packet G f χ U ((2*a+2*b+4)*n)) := by
  obtain ⟨x,hx⟩ := hne
  let S := (fun y : Ext U.active => rat y.label) '' D
  have hM : (M G χ).rank ≤ a*n := by
    rw [← U.active_rank,← Ext.columnSpace_rank]
    exact (Submodule.finrank_mono hL).trans hd
  let π := (Mrat G χ).range.mkQ
  have hl : finrank ℚ (L.map π) ≤ a*n :=
    (Submodule.finrank_map_le π L).trans hd
  have hx' : rat x.label ∈ S := ⟨x,hx,rfl⟩
  have hv := vertical_basis G χ (k := b) hM hx' (L.map π) 0 hl
    (by rintro _ ⟨y,hy,rfl⟩; rw [sub_zero]; exact ⟨_,(hs y hy).2,rfl⟩) (rat η.label)
    (by rintro _ ⟨y,hy,rfl⟩; exact (hs y hy).1)
  obtain ⟨_,hsize,β,_,hrank,_⟩ := hv
  refine ⟨D,hD,x.label,_,β,hM.trans (Nat.mul_le_mul_right n ?_),
    hsize.trans (Nat.mul_le_mul_right n ?_),le_sup_left,?_,
    fun i => (hrank i).trans (Nat.mul_le_mul_right n ?_),
    (Star.antitone_eps (Nat.mul_le_mul_right n ?_)).trans he⟩
  · omega
  · omega
  · intro y hy
    have ht : rat (y.label-x.label) = rat y.label - rat x.label := by
      ext i
      simp [rat]
    rw [coset,ht]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,⟨y,hy,rfl⟩,rfl⟩)
  · omega
  · omega

#print axioms packet_of_labels
end Cyclic.Sharp.Vertical
end
