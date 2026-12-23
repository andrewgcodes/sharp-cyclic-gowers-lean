import SharpPartnersReflect
import SharpGowersSignalDefs

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal ComplexConjugate Matrix
namespace Cyclic.Sharp.Reflect
open Euclid (Three Four)
open Cyclic.Sharp.Star (Param law)
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {m : Measure G} [SFinite m] [m.IsAddLeftInvariant]
  {p : G → ℝ} {f : G → ℂ} {T : Param G → ℂ} {F : Family G}

variable {J : Signal.Integrand G} {t : Four G → ℂ} {B : Set G}

omit [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma upper_free (f : G → ℂ) (B : Set G) :
    onFace (off (atBase f B) 2) 3 = same f := by
  funext v
  have h : (insert 3 v : Vtx).erase 2 ≠ ∅ := by
    apply nonempty_iff_ne_empty.mp
    exact ⟨3,mem_erase.mpr ⟨by decide,mem_insert_self _ _⟩⟩
  exact if_neg h

omit [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] in
lemma lower_mask (f : G → ℂ) (B : Set G) (h : Fin 4 → G) (x : G) :
    Gowers.face 3 (off (atBase f B) 2) h x =
      {u | u ∈ B ∧ u+h 2 ∈ B}.indicator (Gowers.face 3 (same f) h) x := by
  by_cases hx : x ∈ {u | u ∈ B ∧ u+h 2 ∈ B}
  · rw [Set.indicator_of_mem hx]
    apply prod_congr rfl
    intro v _
    rw [off,atBase,same]
    split
    · next hv =>
      rw [Set.indicator_of_mem]
      rcases (erase_empty v 2).mp hv with rfl|rfl
      · simpa using hx.1
      · simpa using hx.2
    · rfl
  · rw [Set.indicator_of_notMem hx]
    change ¬ (x ∈ B ∧ x+h 2 ∈ B) at hx
    rcases not_and_or.mp hx with h₀|h₁
    · apply prod_eq_zero (mem_powerset.mpr (empty_subset _))
      simp [off,atBase,h₀]
    · have hv : ({2} : Vtx) ⊆ univ.erase 3 :=
        singleton_subset_iff.mpr (mem_erase.mpr ⟨by decide,mem_univ _⟩)
      apply prod_eq_zero (mem_powerset.mpr hv)
      simp [off,atBase,h₁]

omit [MeasurableNeg G] [SFinite m] [m.IsAddLeftInvariant] in
lemma edge_pair (B : Set G) (hb : MeasurableSet B)
    (he : ∀ z h k x, J z (h,k) x = part 3 t (same f) x (h,k,z)) (u : Three G) :
    pair m 3 t (off (atBase f B) 2) u =
      Signal.SB m J B u.2.2 (u.1,u.2.1) * conj (Signal.S m J u.2.2 (u.1,u.2.1)) := by
  have hm : MeasurableSet {x | x ∈ B ∧ x+u.2.2 ∈ B} :=
    hb.inter ((measurable_id.add measurable_const) hb)
  rw [pair,upper_free,Signal.SB,Signal.S,← integral_indicator hm]
  congr 1
  · unfold faceMean
    refine integral_congr_ae (ae_of_all _ (fun x => ?_))
    dsimp only
    rw [part,lower_mask]
    have he' : fill (G:=G) 3 0 u 2 = u.2.2 := rfl
    simp only [Set.indicator,Set.mem_ofPred_eq,he,he',part]
    split <;> simp
  · simp only [faceMean,he]

theorem edge_shared (hT : Phase T) (ht : Factor T 3 t) (hF : Signal.Frame m f J)
    (he : ∀ z h k x, J z (h,k) x = part 3 t (same f) x (h,k,z)) (hB : MeasurableSet B) :
    (∫ z in edge B 2, integrand T (same f) z ∂law m) =
      ∫ u : Three G, Signal.SB m J B u.2.2 (u.1,u.2.1) *
        conj (Signal.S m J u.2.2 (u.1,u.2.1)) ∂shared m := by
  have hs : Star.Base m (Star.square f) :=
    ⟨hF.meas.norm.pow_const _,fun _ => sq_nonneg _,hF.integrable,hF.mass⟩
  have hp := Star.base_power hF.meas hF.one hs
  have h := (pair_formula hp hT ht ((base_mask hB hF.meas).off 2)).2
  rw [mixed,edge_identity,integral_indicator (measurable_edge hB _)] at h
  exact h.trans (integral_congr_ae (ae_of_all _ (edge_pair B hB he)))

#print axioms edge_shared

end Cyclic.Sharp.Reflect
end
