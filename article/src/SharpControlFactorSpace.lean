import SharpControlFactorClosed
import SharpControlProjectionCond
import SharpCoordHaarDefs
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The compact metric factor of a real kernel

The subgroup defining the quotient is the preimage of the image of the
source lattice. Its cosets identify exactly a kernel displacement followed
by a lattice translation. The measurable factor below is independent of
any choices of chart, dilation, or metric on the new quotient.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord MeasureTheory
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {P : Vec d → Prop} {Y : Type} [MetricSpace Y] {q : G.Space → Y}

def constantAlong (G : Model d) (P : Vec d → Prop) {A : Type} (f : G.Space → A) :=
  ∀ x k, P k → f (G.project (G.mul x k)) = f (G.project x)

@[instance_reducible] def kernelSigma (G : Model d) (P : Vec d → Prop) : MeasurableSpace G.Space where
  MeasurableSet' s := MeasurableSet s ∧ constantAlong G P (fun x => x ∈ s)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => rfl⟩
  measurableSet_compl s h := ⟨h.1.compl,fun x k hk => congrArg Not (h.2 x k hk)⟩
  measurableSet_iUnion f h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun x k hk => ?_⟩
    simp only [Set.mem_iUnion]
    exact congrArg Exists (funext fun i => (h i).2 x k hk)

structure Represents (G : Model d) (P : Vec d → Prop) (q : G.Space → Y) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  fibers : ∀ x y, q (G.project x) = q (G.project y) ↔
    ∃ k, P k ∧ G.EquivMod (G.mul x k) y

namespace Represents
variable (h : Represents G P q)
include h

lemma invariant : constantAlong G P q :=
  fun x k hk => ((h.fibers x _).mpr ⟨k,hk,.refl _⟩).symm

lemma through {A : Type} {f : G.Space → A} (hf : constantAlong G P f) :
    Function.FactorsThrough f q := by
  intro x y he
  obtain ⟨u,rfl⟩ := G.project_surjective x
  obtain ⟨v,rfl⟩ := G.project_surjective y
  obtain ⟨k,hk,hu⟩ := (h.fibers u v).mp he
  exact (hf u k hk).symm.trans (congrArg f (G.project_eq.mpr hu))

lemma sigma [SecondCountableTopology Y] :
    kernelSigma G P = MeasurableSpace.comap q (borel Y) := by
  apply MeasurableSpace.ext
  intro s
  rw [MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨hs,hf⟩
    have he : q ⁻¹' (q '' s) = s := by
      ext x
      constructor
      · rintro ⟨y,hy,hxy⟩
        exact (iff_of_eq (h.through hf hxy)).mp hy
      exact fun hx => ⟨x,hx,rfl⟩
    refine ⟨q '' s,?_,he⟩
    rw [← h.continuous.map_eq_borel h.surjective]
    change MeasurableSet (q ⁻¹' (q '' s))
    rwa [he]
  rintro ⟨t,ht,rfl⟩
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  refine ⟨h.continuous.measurable ht,?_⟩
  exact fun x k hk => congrArg (fun y => y ∈ t) (h.invariant x k hk)

end Represents

namespace Filtered
variable (h : Filtered G J φ)

def factor (h : Filtered G J φ) : G.Space → G.Point ⧸ h.subgroup :=
  Quotient.lift (fun x : G.Point => QuotientGroup.mk x)
    (fun _ _ he => QuotientGroup.eq.mpr (h.contains_lattice (QuotientGroup.leftRel_apply.mp he)))

lemma factor_continuous : Continuous h.factor :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr QuotientGroup.continuous_mk

lemma factor_surjective : Function.Surjective h.factor := by
  intro p
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective p
  exact ⟨G.project (G.ofVec.symm g),rfl⟩

lemma factor_fibers (x y : Vec d) :
    h.factor (G.project x) = h.factor (G.project y) ↔
      ∃ k, φ k = 0 ∧ G.EquivMod (G.mul x k) y := by
  change (QuotientGroup.mk (s := h.subgroup) (G.ofVec x)) = QuotientGroup.mk (G.ofVec y) ↔ _
  rw [QuotientGroup.eq]
  change (∃ b, integral b ∧ φ (G.mul (G.inv x) y) = φ b) ↔ _
  constructor
  · rintro ⟨b,hb,he⟩
    refine ⟨G.mul (G.mul (G.inv x) y) (G.inv b),?_,Model.equiv_iff.mpr ⟨b,hb,?_⟩⟩
    · rw [h.mul,he,h.inv,J.mul_inv]
    rw [G.assoc,G.inv_mul_cancel_right,G.mul_inv_cancel]
  rintro ⟨k,hk,he⟩
  obtain ⟨b,hb,rfl⟩ := Model.equiv_iff.mp he
  exact ⟨b,hb,by rw [G.assoc,G.inv_mul_cancel,h.mul,hk,J.zero_mul]⟩

include h in
theorem compact_factor (hc : Continuous φ) (hs : ScaledAxes φ)
    (hd : ∀ x, integral (φ x) → ∃ y, integral y ∧ φ x = φ y)
    (he : ∀ k, φ k = 0 ↔ P k) :
    ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧
      ∃ q : G.Space → Y, Represents G P q := by
  let _ : IsClosed (h.subgroup : Set G.Point) := h.subgroup_closed hc hs hd
  have ht : CompactSpace (G.Point ⧸ h.subgroup) := by
    have h' := isCompact_range h.factor_continuous
    rw [h.factor_surjective.range_eq] at h'
    exact ⟨h'⟩
  let m := TopologicalSpace.metrizableSpaceMetric (G.Point ⧸ h.subgroup)
  refine ⟨_,m,ht,h.factor,h.factor_continuous,h.factor_surjective,fun x y => ?_⟩
  simp only [h.factor_fibers,he]

#print axioms factor_fibers
#print axioms compact_factor
end Filtered
#print axioms Represents.sigma
end Cyclic.Sharp.Transfer
