import OrdersPolarOrdinary

/-! At each displacement the ordinary component
is the symmetric average of a trilinear form in the common
visible list. Keep the linear space of all such components. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open Response (Point MeasuredGraph toSteps)
open Response.TripleSlope (entry companion)
open Response.Refine (left right)
open NearFour (Freiman)
open NearFour.Exact (Tri Extends)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t d : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (Z : ZMod p → Vec d)


def sweep (h : X p 3) : (Point (ZMod p) → ℝ) →ₗ[ℝ] ℝ where
  toFun P := ∑ j, alternating (fun w => P ((toSteps p).symm (pointOn G h j w)))
  map_add' := by
    intro P Q
    simp only [Pi.add_apply,alternating,mul_add,sum_add_distrib]
  map_smul' := by
    intro c P
    simp only [Pi.smul_apply,smul_eq_mul,alternating,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def plain : Submodule ℝ (Point (ZMod p) → ℝ) where
  carrier := {P | ∃ T : Tri d, ∀ h, G.T h → sweep G h P = average (Z ∘ h) T}
  zero_mem' := ⟨0,fun _ _ => by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro P Q ⟨U,hU⟩ ⟨V,hV⟩
    exact ⟨U+V,fun h hh => by rw [map_add,map_add,hU h hh,hV h hh]⟩
  smul_mem' := by
    rintro c P ⟨U,hU⟩
    exact ⟨c • U,fun h hh => by rw [map_smul,map_smul,hU h hh]⟩

lemma plain_read {P : Point (ZMod p) → ℝ} (hP : P ∈ plain G Z) :
    ∃ T : Tri d, ∀ h, G.T h → sweep G h P = average (Z ∘ h) T := hP

lemma plain_total {I : Type} [Fintype I] (P : I → Point (ZMod p) → ℝ)
    (hP : ∀ i, P i ∈ plain G Z) : (fun x => ∑ i, P i x) ∈ plain G Z := by
  have h : (fun x => ∑ i, P i x) = ∑ i, P i := funext fun _ => (Finset.sum_apply _ _ _).symm
  rw [h]
  exact (plain G Z).sum_mem fun i _ => hP i

#print axioms plain_read
#print axioms plain_total

end Cyclic.Orders.Joint.Polarize
end
