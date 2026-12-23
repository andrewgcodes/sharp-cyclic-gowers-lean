import OrdersDriftRestore

/-! Averaging a lift of the additive defect gives an exact
homomorphism. The four defects in the cocycle are combined
before the short-period condition is applied. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
variable {X : Type} [AddCommGroup X] [Fintype X]

lemma average {z : X → X → Vec r} (hz : ∀ x y, ‖z x y‖ ≤ D)
    (he : ∀ x y a, z x (y+a)+z y a-z (x+y) a-z x y ∈ W) :
    ∃ c : X → Vec r, (∀ x, ‖c x‖ ≤ D) ∧
      ∀ x y, c x+c y-c (x+y)-z x y ∈ W := by
  let c := fun x => (Fintype.card X:ℝ)⁻¹ • ∑ y, z x y
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨c,?_,?_⟩
  · intro x
    unfold c
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun y _ => hz x y)).trans_eq (by simp))
  intro x y
  have ht : (∑ a, z x (y+a)) = ∑ a, z x a := Equiv.sum_comp (Equiv.addLeft y) (z x)
  have hw := W.smul_mem (Fintype.card X:ℝ)⁻¹
    (W.sum_mem (t:=univ) fun i _ => he x y i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,ht,sum_const,card_univ,
    smul_sub,smul_sub,smul_add,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne'] at hw
  exact hw

theorem corrected (hg : Gap U W R) (hD : 4*D ≤ R)
    (g : X → Space U W)
    (ha : ∀ x y, Close (step U W) D (g x+g y-g (x+y))) :
    ∃ P : X →+ Space U W, ∀ x, Close (step U W) D (g x-P x) := by
  unfold Close at ha
  choose z hz hh using ha
  have he (x y a : X) : z x (y+a)+z y a-z (x+y) a-z x y ∈ W := by
    apply near_zero hg
    · apply (norm_sub_le _ _).trans
      linarith [norm_sub_le (z x (y+a)+z y a) (z (x+y) a),
        norm_add_le (z x (y+a)) (z y a),hz x (y+a),hz y a,hz (x+y) a,hz x y]
    rw [map_sub,map_sub,map_add,hh,hh,hh,hh,add_assoc x y a]
    abel
  obtain ⟨c,hc,h⟩ := average hz he
  let f := fun x => g x - step U W (c x)
  have hf (x y) : f (x+y) = f x + f y := by
    have H := step_zero hg (h x y)
    rw [map_sub,map_sub,map_add,hh] at H
    unfold f
    rw [← sub_eq_zero]
    convert H using 1
    abel
  refine ⟨AddMonoidHom.mk' f hf,fun x => ⟨c x,hc x,?_⟩⟩
  change _ = g x - (g x - _)
  rw [sub_sub_cancel]

#print axioms corrected
end Cyclic.Orders.Joint.Drift
end
