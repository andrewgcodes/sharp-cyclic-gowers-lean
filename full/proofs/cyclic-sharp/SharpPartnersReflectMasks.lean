import SharpPartnersReflectGCS

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {B : Set G} {T : Param G → ℂ}
  {F : Family G} {f : G → ℂ}

def mask (P : Vtx → Prop) (B : Set G) (f : G → ℂ) : Family G :=
  fun v => if P v then B.indicator f else f

def requires (P : Vtx → Prop) (B : Set G) := {z : Param G | ∀ v, P v → vertex z v ∈ B}

lemma mask_integrand (P : Vtx → Prop) (T : Param G → ℂ) (B : Set G) (f : G → ℂ) :
    integrand T (mask P B f) = (requires P B).indicator (integrand T (same f)) := by
  funext z
  by_cases hz : z ∈ requires P B
  · rw [Set.indicator_of_mem hz]
    have he (v : Vtx) : mask P B f v (vertex z v) = f (vertex z v) := by
      unfold mask
      split
      · next h => exact Set.indicator_of_mem (hz _ h) _
      · rfl
    rw [integrand,integrand,Gowers.cube,Gowers.cube]
    exact congrArg (T z * ·) (prod_congr rfl fun v _ => congrArg _ (he v))
  · rw [Set.indicator_of_notMem hz,integrand,Gowers.cube, mul_eq_zero]
    unfold requires at hz
    simp only [Set.mem_ofPred_eq,not_forall] at hz
    obtain ⟨v,h⟩ := hz
    obtain ⟨hp,hv⟩ := h
    exact Or.inr (prod_eq_zero (mem_univ v) (by
      unfold vertex at hv
      rw [mask,if_pos hp,Set.indicator_of_notMem hv,Gowers.twist_zero]))

lemma base_identity (B : Set G) (f : G → ℂ) (T : Param G → ℂ) :
    integrand T (atBase f B) = (Prod.fst ⁻¹' B).indicator (integrand T (same f)) := by
  have he : requires (fun v => v = ∅) B = Prod.fst ⁻¹' B := by
    ext z
    simp [requires,vertex]
  have h : atBase f B = mask (fun v => v=∅) B f := by
    funext v
    by_cases hv : v = ∅ <;> simp [atBase,mask,hv]
  rw [h,mask_integrand,he]

lemma erase_empty (v : Vtx) (i : Fin 4) : v.erase i = ∅ ↔ v = ∅ ∨ v = {i} := by
  constructor
  · intro h
    by_cases hi : i ∈ v
    · exact Or.inr (by rw [← insert_erase hi,h,insert_empty_eq])
    · exact Or.inl ((erase_eq_of_notMem hi).symm.trans h)
  · rintro (rfl|rfl) <;> simp

lemma edge_identity (B : Set G) (f : G → ℂ) (T : Param G → ℂ) (i : Fin 4) :
    integrand T (off (atBase f B) i) = (edge B i).indicator (integrand T (same f)) := by
  have he : requires (fun v => v.erase i = ∅) B = edge B i := by
    ext z
    simp only [requires,edge,Set.mem_ofPred_eq,erase_empty,vertex]
    constructor
    · intro h
      exact ⟨by simpa using h ∅ (Or.inl rfl),by simpa using h {i} (Or.inr rfl)⟩
    · rintro h v (rfl|rfl) <;> simp [h.1,h.2]
  have h : off (atBase f B) i = mask (fun v => v.erase i=∅) B f := by
    funext v
    by_cases hv : v.erase i = ∅ <;> simp [off,atBase,mask,hv]
  rw [h,mask_integrand,he]

lemma internal_identity (B : Set G) (f : G → ℂ) (T : Param G → ℂ) :
    integrand T (same (B.indicator f)) = (internal B).indicator (integrand T (same f)) := by
  have he : requires (fun _ => True) B = internal B := by ext; simp [requires,internal]
  have h : same (B.indicator f) = mask (fun _ => True) B f := by funext v; simp [same,mask]
  rw [h,mask_integrand,he]

variable [MeasurableSpace G] [MeasurableAdd₂ G]

lemma measurable_internal (hB : MeasurableSet B) : MeasurableSet (internal B) := by
  rw [internal,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun v => measurable_vertex v hB)

lemma measurable_edge (hB : MeasurableSet B) (i : Fin 4) : MeasurableSet (edge B i) :=
  (measurable_fst hB).inter ((measurable_fst.add (measurable_dir i)) hB)

omit [MeasurableAdd₂ G] [AddCommGroup G] in
lemma masked (hB : MeasurableSet B) (hf : Measurable f) (P : Vtx → Prop) :
    Masked (Star.power f) (mask P B f) := by
  constructor
  · intro v
    unfold mask
    split
    · exact hf.indicator hB
    · exact hf
  · intro v x
    rw [Star.power,← Real.rpow_mul (norm_nonneg _),show (16/5:ℝ)*(5/16) = 1 by norm_num,
      Real.rpow_one]
    by_cases hv : P v
    · rw [mask,if_pos hv]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,norm_zero]
        exact norm_nonneg _
    · rw [mask,if_neg hv]

omit [MeasurableAdd₂ G] [AddCommGroup G] in
lemma base_mask (hB : MeasurableSet B) (hf : Measurable f) :
    Masked (Star.power f) (atBase f B) := by
  have h : atBase f B = mask (fun v => v=∅) B f := by
    funext v
    by_cases hv : v = ∅ <;> simp [atBase,mask,hv]
  rw [h]
  exact masked hB hf _

#print axioms edge_identity
#print axioms internal_identity

end Cyclic.Sharp.Reflect
end
