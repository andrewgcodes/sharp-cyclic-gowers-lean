import OrdersRecloseJoint

/-! Append real columns formed from the original
readout. The extended representation carries zero in the
new positions, and every integral dual test pulls back to
an integral test of the original list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)
variable {d m p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (ω : Fin m → Vec d)
    {l : Vec (d+m) →ₗ[ℝ] ℝ} {ρ : ℝ}


def fold (ω : Fin m → Vec d) : Vec (d+m) →ₗ[ℝ] Vec d :=
  Axis.fst d m + (Fintype.linearCombination ℝ ω).comp (Axis.snd d m)

def enlarged := χ.comp (fold ω)

lemma fold_original (x : Vec d) : fold ω (insertTop m x) = x := by
  change fold ω (Fin.append x (0 : Vec m)) = _
  simp only [fold,LinearMap.add_apply,LinearMap.comp_apply,Axis.fst_append,
    Axis.snd_append,map_zero,add_zero]

def backAxis (d : ℕ) (i : Fin m) : Vec (d+m) := Fin.append (0 : Vec d) (axis i)

lemma back_integer (i : Fin m) : integral (backAxis d i) := by
  apply app_integer Coord.integral_zero
  intro j
  refine ⟨if j=i then 1 else 0,?_⟩
  simp [axis,Pi.single_apply]

lemma fold_back (i : Fin m) : fold ω (backAxis d i) = ω i := by
  simp only [fold,backAxis,LinearMap.add_apply,LinearMap.comp_apply,Axis.fst_append,
    Axis.snd_append,zero_add,Fintype.linearCombination_apply]
  simp [axis,Pi.single_apply,ite_smul]

lemma bound_original (x : Vec d) : ‖insertTop m x‖ ≤ ‖x‖ :=
  (Test.app_norm ..).trans (by rw [norm_zero,max_eq_left (norm_nonneg _)])

lemma enlarge_original (x : Vec d) :
    enlarged χ ω (insertTop m x) = χ x := by
  rw [enlarged,LinearMap.comp_apply,fold_original]

lemma smaller_tube (hρ : 0 ≤ ρ) (hl : Tube (enlarged χ ω) ρ l) :
    Tube χ ρ (l.comp (insertTop m)) := by
  obtain ⟨hi,α,hα⟩ := hl
  refine ⟨fun x hx => hi _ (insert_integer hx),α,?_⟩
  intro x
  have h := hα (insertTop m x)
  rw [enlarge_original] at h
  exact h.trans (mul_le_mul_of_nonneg_left (bound_original _) hρ)

#print axioms fold_back
#print axioms enlarge_original
#print axioms smaller_tube

end Cyclic.Orders.Joint.Reclose
end
