import SharpPartnersMeasureDefs
import SharpDenomLastDefs

/-! Atomic measures on a countable label space. Each of the four ways
to retain three labels is an invertible reindexing of the atoms. -/

noncomputable section
namespace Cyclic.Sharp.Last
open MeasureTheory MeasureTheory.Measure
open scoped Classical BigOperators ENNReal
set_option autoImplicit false

open Euclid
variable {I A : Type} [MeasurableSpace A]

def atoms (w : I → ℝ≥0∞) (f : I → A) : Measure A :=
  Measure.sum fun i => w i • Measure.dirac (f i)

theorem atoms_total (w : I → ℝ≥0∞) (f : I → A) :
    atoms w f Set.univ = ∑' i, w i := by
  rw [atoms,Measure.sum_apply _ MeasurableSet.univ]
  simp

theorem atoms_singleton [MeasurableSpace I] [MeasurableSingletonClass I]
    (w : I → ℝ≥0∞) (i : I) : atoms w id {i} = w i := by
  rw [atoms,Measure.sum_apply _ (measurableSet_singleton i),tsum_eq_single i]
  · simp
  · intro j hji
    simp [hji]

theorem atoms_ae (w : I → ℝ≥0∞) (f : I → A)
    [Countable A] [MeasurableSingletonClass A] (P : A → Prop) (hp : ∀ i, P (f i)) :
    ∀ᵐ x ∂atoms w f, P x := by
  rw [ae_iff,atoms,Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  simp [Measure.dirac_apply,Set.indicator, hp]

theorem atoms_map_le [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    [MeasurableSingletonClass A] [Countable A]
    (w : I → ℝ≥0∞) (f : I → A) (π : A → I) (ν : Measure I)
    (he : Function.Bijective (π ∘ f)) (hw : ∀ i, w i ≤ ν {π (f i)}) :
    (atoms w f).map π ≤ ν := by
  let e := Equiv.ofBijective (π ∘ f) he
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply (measurable_of_countable _) hS,atoms,
    Measure.sum_apply _ ((measurable_of_countable π) hS)]
  calc
    _ ≤ ∑' i, (ν {e i} • Measure.dirac (e i)) S := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      have hd : Measure.dirac (f i) (π ⁻¹' S) = Measure.dirac (e i) S := by
        simp [Measure.dirac_apply,Set.indicator,e]
      rw [hd]
      exact mul_le_mul_left (hw i) _
    _ = ν S := by
      rw [e.tsum_eq (fun j => (ν {j} • Measure.dirac j) S),
        ← Measure.sum_apply _ hS,Measure.sum_smul_dirac]

variable {G : Type} [AddCommGroup G]

def complete (u : Three G) : Four G := (u.1,u.2.1,u.2.2,u.2.1+u.2.2-u.1)

theorem complete_rel (u : Three G) :
    (complete u).1 - (complete u).2.1 - (complete u).2.2.1 + (complete u).2.2.2 = 0 := by
  unfold complete
  dsimp
  abel

theorem bij1 : Function.Bijective (omit1 ∘ (complete (G:=G))) := by
  let inv := fun v : Three G => (v.1+v.2.1-v.2.2,v.1,v.2.1)
  have hl : Function.LeftInverse inv (omit1 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit1]
  have hr : Function.RightInverse inv (omit1 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit1]
  exact ⟨hl.injective,hr.surjective⟩

theorem bij2 : Function.Bijective (omit2 ∘ (complete (G:=G))) := by
  let inv := fun v : Three G => (v.1,v.2.2+v.1-v.2.1,v.2.1)
  have hl : Function.LeftInverse inv (omit2 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit2]
  have hr : Function.RightInverse inv (omit2 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit2]
  exact ⟨hl.injective,hr.surjective⟩

theorem bij3 : Function.Bijective (omit3 ∘ (complete (G:=G))) := by
  let inv := fun v : Three G => (v.1,v.2.1,v.2.2+v.1-v.2.1)
  have hl : Function.LeftInverse inv (omit3 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit3,add_comm]
  have hr : Function.RightInverse inv (omit3 ∘ complete) := by
    rintro ⟨i,j,l⟩
    simp [inv,complete,omit3,add_comm]
  exact ⟨hl.injective,hr.surjective⟩

theorem bij4 : Function.Bijective (omit4 ∘ (complete (G:=G))) :=
  Function.bijective_id

omit [AddCommGroup G] in
theorem atoms_triple [MeasurableSpace G] [MeasurableSingletonClass G]
    (w : G → ℝ≥0∞) [IsFiniteMeasure (atoms w id)] (v : Three G) :
    let μ := atoms w id
    μ.prod (μ.prod μ) {v} = w v.1 * w v.2.1 * w v.2.2 := by
  have he : ({v} : Set (Three G)) = {v.1} ×ˢ ({v.2.1} ×ˢ {v.2.2}) := by
    rw [Set.singleton_prod_singleton,Set.singleton_prod_singleton]
  dsimp
  rw [he,Measure.prod_prod,Measure.prod_prod,atoms_singleton,atoms_singleton,
    atoms_singleton,mul_assoc]

#print axioms atoms_map_le
#print axioms atoms_triple
end Cyclic.Sharp.Last
end
