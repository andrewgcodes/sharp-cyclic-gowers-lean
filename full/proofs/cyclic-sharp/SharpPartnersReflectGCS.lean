import SharpPartnersReflectCS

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

open Gowers (restrictFaces)

theorem iterate (hp : Star.Base m p) (hT : Phase T) (hF : Masked p F) (s : Vtx) :
    ‖mixed m T F‖^(2^s.card) ≤
      ∏ v ∈ s.powerset, ‖mixed m T (restrictFaces s v F)‖ := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    have h : restrictFaces ∅ ∅ F = F := by funext w; simp [restrictFaces]
    simp [h]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',pow_mul,prod_powerset_insert hi]
    apply le_trans (pow_le_pow_left₀ (sq_nonneg _) (reflect hp hT hF i) _)
    rw [mul_pow]
    apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
    · apply (ih (hF.off i)).trans_eq
      refine prod_congr rfl fun v hv => ?_
      have hvi : i ∉ v := fun h => hi (mem_powerset.mp hv h)
      have he : restrictFaces s v (off F i) = restrictFaces (insert i s) v F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j=i
        · simp [hj,hvi]
        · simp [hj]
      rw [he]
    · apply (ih (hF.onFace i)).trans_eq
      refine prod_congr rfl fun v _ => ?_
      have he : restrictFaces s v (onFace F i) =
          restrictFaces (insert i s) (insert i v) F := by
        funext w
        apply congrArg F
        ext j
        by_cases hj : j=i <;> simp [hj]
      rw [he]

theorem gcs (hp : Star.Base m p) (hT : Phase T) (hF : Masked p F) :
    ‖mixed m T F‖^16 ≤ ∏ v, ‖mixed m T (same (F v))‖ := by
  have he (v : Vtx) : restrictFaces univ v F = same (F v) := by
    funext w
    unfold restrictFaces same
    apply congrArg F
    ext i
    simp
  have h := iterate hp hT hF univ
  rw [powerset_univ,card_univ,Fintype.card_fin] at h
  simp only [he] at h
  exact h

theorem gcs_one (hp : Star.Base m p) (hT : Phase T) (hF : Masked p F) (u : Vtx) :
    ‖mixed m T F‖^16 ≤ ‖mixed m T (same (F u))‖ := by
  apply (gcs hp hT hF).trans
  rw [← mul_prod_erase _ _ (mem_univ u)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply prod_le_one (fun _ _ => norm_nonneg _)
  exact fun v _ => mixed_unit hT hp ⟨fun _ => hF.meas v,fun _ => hF.bound v⟩

theorem reflect_signed (hp : Star.Base m p) (hT : Phase T) (hF : Masked p F) (i : Fin 4) :
    ‖mixed m T F‖^2 ≤ (mixed m T (off F i)).re := by
  have h := (reflect hp hT hF i).trans
    (mul_le_of_le_one_right (norm_nonneg _) (mixed_unit hT hp (hF.onFace i)))
  apply h.trans_eq
  obtain ⟨t,ht,_,he⟩ := hT.split i
  have h' : Factor T i t := ⟨ht,he⟩
  rw [positive_off hp hT h' hF,Complex.ofReal_re,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

#print axioms gcs
#print axioms gcs_one
#print axioms reflect_signed

end Cyclic.Sharp.Reflect
end
