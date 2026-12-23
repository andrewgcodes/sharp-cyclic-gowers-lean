import OrdersHeightShear

/-! Adding unit axes in the first block to the rounded
lifts gives a short spanning set without assuming the
chosen vectors generate the subgroup over the integers. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open NearFour (Vec)
open Coord (integral axis)
open scoped Classical BigOperators
set_option autoImplicit false
variable {q : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Λ : AddSubgroup V} {R : ℝ} (B : V →ₗ[ℝ] Vec q)


def shortSet (Λ : AddSubgroup V) (R : ℝ) := {x : Vec q × V | x ∈ sheared B Λ ∧ ‖x‖ ≤ R}

def shortSpace (Λ : AddSubgroup V) (R : ℝ) : Submodule ℝ (Vec q × V) :=
  Submodule.span ℝ (shortSet B Λ R)

theorem top_span (Λ : AddSubgroup V) (hr : 1 ≤ R) (x : Vec q) :
    (x,(0:V)) ∈ shortSpace B Λ R := by
  have hu (i : Fin q) : (axis i 1,(0:V)) ∈ shortSpace B Λ R := by
    apply Submodule.subset_span
    refine ⟨top_mem B Λ i,?_⟩
    simpa only [Prod.norm_def,Nil.norm_axis,abs_one,norm_zero,max_eq_left zero_le_one] using hr
  have he : (∑ i, x i • (axis i 1,(0:V))) = (x,0) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum,Finset.sum_apply,axis]
    simp [Prod.snd_sum]
  rw [← he]
  exact (shortSpace B Λ R).sum_mem fun i _ => (shortSpace B Λ R).smul_mem _ (hu i)

theorem lower_span (Λ : AddSubgroup V) (hr : 1 ≤ R) :
    Submodule.span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ R} ≤
      (shortSpace B Λ R).comap (LinearMap.inr ℝ (Vec q) V) := by
  apply Submodule.span_le.mpr
  rintro v ⟨hv,hv'⟩
  have hl : shortLift B v ∈ shortSpace B Λ R :=
    Submodule.subset_span (show shortLift B v ∈ shortSet B Λ R from
      ⟨short_mem B hv,short_bound B (by linarith) hv'⟩)
  change ((0:Vec q),v) ∈ shortSpace B Λ R
  have he : ((0:Vec q),v) = shortLift B v - ((shortLift B v).1,0) := by
    apply Prod.ext <;> simp [shortLift]
  rw [he]
  exact (shortSpace B Λ R).sub_mem hl (top_span B Λ hr _)

theorem short_spans (hr : 1 ≤ R) (h : Submodule.span ℝ {v : V | v ∈ Λ ∧ ‖v‖ ≤ R} = ⊤) :
    shortSpace B Λ R = ⊤ := by
  apply top_unique
  rintro ⟨x,v⟩ _
  have hv : v ∈ Submodule.span ℝ {w : V | w ∈ Λ ∧ ‖w‖ ≤ R} := by rw [h]; trivial
  have hl : ((0:Vec q),v) ∈ shortSpace B Λ R := lower_span B Λ hr hv
  have hh := (shortSpace B Λ R).add_mem (top_span B Λ hr x) hl
  simpa using hh

#print axioms top_span
#print axioms lower_span
#print axioms short_spans

end Cyclic.Orders.Joint.Height
end
