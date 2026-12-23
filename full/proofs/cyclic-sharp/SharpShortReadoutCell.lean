import SharpRegularDefs
import SharpCoordHaar

/-! Translating the whole real coordinate box preserves its projected
law. The translation here is ordinary vector addition, even though the
quotient is formed using the model group law. -/
noncomputable section
namespace Cyclic.Sharp.Regular
open Coord MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def measFourth (G : Model d) (f : G.Space → ℂ) : ℂ :=
  ∫ x, ∏ w : Vertex 4, Gowers.twist w.card (f (x w)) ∂G.haarFour

lemma measFourth_readout (F : Readout G) : measFourth G F = fourth G F := rfl

namespace Shift
theorem exists_box (b x : Vec d) : ∃ y, G.EquivMod x y ∧ InBox (y-b) := by
  have aux (n : ℕ) : ∃ y, G.EquivMod x y ∧ ∀ i, G.w i < n →
      0 ≤ y i - b i ∧ y i - b i < 1 := by
    induction n with
    | zero => exact ⟨x,.refl _,fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨y,he,hy⟩ := ih
      let a : Vec d := fun i => if G.w i = n then ↑(-⌊y i - b i⌋) else 0
      have ha : Coord.integral a := by
        intro i
        by_cases h : G.w i = n
        · exact ⟨-⌊y i-b i⌋,if_pos h⟩
        exact ⟨0,by simp [a,h]⟩
      have hl : G.level n a := fun _ hi => if_neg hi.ne
      refine ⟨_,he.trans (G.equiv_mul ha y),fun i hi => ?_⟩
      rw [G.mul_low (G.level_one _) hl i (by omega)]
      by_cases h : G.w i = n
      · have e : y i + a i - b i = Int.fract (y i - b i) := by
          simp only [a,if_pos h,Int.cast_neg,Int.fract]
          ring
        rw [e]
        exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
      simpa [a,h] using hy i (by omega)
  obtain ⟨y,he,hy⟩ := aux 4
  exact ⟨y,he,fun i => hy i (Nat.lt_succ_of_le (G.degree i))⟩

lemma unique_box {b x y : Vec d} (hx : InBox (x-b)) (hy : InBox (y-b)) (h : G.EquivMod x y) :
    x = y := by
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp h
  have hl (n : ℕ) : G.level n a := by
    induction n with
    | zero => exact fun _ hi => by omega
    | succ n ih =>
      intro i hi
      have e := G.mul_low (G.level_one x) ih i (by omega)
      obtain ⟨z,hz⟩ := ha i
      have h₁ := hx i
      have h₂ := hy i
      simp only [Pi.sub_apply,e,hz] at h₁ h₂
      have h₃ : (-1 : ℝ) < z := by linarith
      have h₄ : (z : ℝ) < 1 := by linarith
      have h₅ : (-1 : ℤ) < z := by exact_mod_cast h₃
      have h₆ : z < 1 := by exact_mod_cast h₄
      simp [hz,show z = 0 by omega]
  rw [G.level_four (hl 4),G.mul_zero]

def box (b : Vec d) : Set G.Point := {x | G.ofVec.symm x - b ∈ cell d}

lemma box_meas (b : Vec d) : MeasurableSet (box G b) :=
  (measurable_id.sub_const b) (measurableSet_cell d)

theorem fundamental (b : Vec d) : IsFundamentalDomain G.lattice.op (box G b) G.pointVolume := by
  apply IsFundamentalDomain.mk' (box_meas G b).nullMeasurableSet
  intro x
  obtain ⟨y,he,hy⟩ := exists_box G b (G.ofVec.symm x)
  obtain ⟨a,ha,rfl⟩ := Model.equiv_iff.mp he
  let u : G.lattice.op := ⟨MulOpposite.op (G.ofVec a),Subgroup.mem_op.mpr ha⟩
  refine ⟨u,(cell_mem _).mpr hy,?_⟩
  intro v hv
  have h (g : G.lattice.op) : G.EquivMod (G.ofVec.symm x) (G.ofVec.symm (g • x)) :=
    G.equiv_mul (a := G.ofVec.symm g.val.unop) (Subgroup.mem_op.mp g.property) _
  have heq : G.ofVec.symm (v • x) = G.ofVec.symm (u • x) :=
    unique_box G ((cell_mem _).mp hv) hy ((h v).symm.trans (h u))
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply mul_left_cancel (a := x)
  exact G.ofVec.symm.injective heq

theorem project_add (b : Vec d) :
    MeasurePreserving (fun x : Vec d => G.project (x+b)) (cellMeasure d) G.haar := by
  have hm : Measurable (fun x : Vec d => G.project (x+b)) :=
    G.project_continuous.measurable.comp (measurable_id.add_const b)
  refine ⟨hm,?_⟩
  ext S hs
  let A := (QuotientGroup.mk : G.Point → G.Space) ⁻¹' S
  have hA : MeasurableSet A := QuotientGroup.continuous_mk.measurable hs
  have hfix (g : G.lattice.op) : (fun x => g • x) ⁻¹' A = A := by
    ext x
    exact iff_of_eq (congrArg (fun q => q ∈ S)
      (QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.mp g.property)))
  have he := (fundamental G b).measure_set_eq G.fundamental_right hA hfix
  let T : Vec d → G.Point := fun x => G.ofVec (x+b)
  have ht : MeasurePreserving T volume G.pointVolume := measurePreserving_add_right volume b
  have hp := ht.measure_preimage (hA.inter (box_meas G b)).nullMeasurableSet
  rw [Set.preimage_inter] at hp
  have hb : T ⁻¹' box G b = cell d := by
    ext x
    change x + b - b ∈ cell d ↔ x ∈ cell d
    rw [add_sub_cancel_right]
  rw [hb] at hp
  rw [Measure.map_apply hm hs,Model.haar,Measure.map_apply G.project_continuous.measurable hs,
    cellMeasure,Measure.restrict_apply (hm hs),Measure.restrict_apply (G.project_continuous.measurable hs)]
  exact hp.trans he

#print axioms project_add
end Shift
end Cyclic.Sharp.Regular
end
