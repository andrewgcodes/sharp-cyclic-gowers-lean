import OrdersHeightCubic
import OrdersCoordGeometry

/-! The mixed block must lie in its original subgroup.
The first block is integral only after undoing its linear
shear. A nearest integer adjustment keeps each lift short. -/
noncomputable section
namespace Cyclic.Orders.Joint.Height
open Finset
open NearFour (Vec)
open Coord (integral axis)
open scoped Classical BigOperators
set_option autoImplicit false
variable {q : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Λ : AddSubgroup V} {R : ℝ} (B : V →ₗ[ℝ] Vec q)


def sheared (Λ : AddSubgroup V) : AddSubgroup (Vec q × V) where
  carrier := {x | x.2 ∈ Λ ∧ integral (x.1 - B x.2)}
  zero_mem' := ⟨Λ.zero_mem,by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨Λ.add_mem ha.1 hb.1,?_⟩
    change integral ((a.1+b.1) - B (a.2+b.2))
    rw [map_add,add_sub_add_comm]
    have hh := ha.2.sub (Coord.integral_zero.sub hb.2)
    simpa only [zero_sub,sub_neg_eq_add] using hh
  neg_mem' := by
    intro a ha
    refine ⟨Λ.neg_mem ha.1,?_⟩
    change integral (-a.1 - B (-a.2))
    rw [map_neg,show -a.1 - -B a.2 = -(a.1 - B a.2) by abel]
    simpa only [zero_sub] using Coord.integral_zero.sub ha.2

def shortLift (v : V) : Vec q × V :=
  (fun i => B v i - (round (B v i) : ℝ),v)

lemma short_mem {v : V} (hv : v ∈ Λ) : shortLift B v ∈ sheared B Λ := by
  refine ⟨hv,fun i => ⟨-round (B v i),?_⟩⟩
  change B v i - (round (B v i) : ℝ) - B v i = ((-round (B v i) : ℤ):ℝ)
  rw [Int.cast_neg]
  ring

lemma short_bound {v : V} (hr : 1/2 ≤ R) (hv : ‖v‖ ≤ R) : ‖shortLift B v‖ ≤ R := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr ?_) hv
  intro i
  rw [Real.norm_eq_abs]
  exact (abs_sub_round (B v i)).trans hr

lemma top_mem (Λ : AddSubgroup V) (i : Fin q) : (axis i 1,(0:V)) ∈ sheared B Λ := by
  refine ⟨Λ.zero_mem,?_⟩
  change integral (axis i 1 - B 0)
  simpa using Coord.axis_int i 1

#print axioms sheared
#print axioms short_mem
#print axioms short_bound
#print axioms top_mem

end Cyclic.Orders.Joint.Height
end
