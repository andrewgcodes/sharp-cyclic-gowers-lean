import OrdersPeel
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import GowersCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! The collision form for an arbitrary weighting of the input
points. A tag fibre contributes the absolute square of a sum. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X D : Type} [Fintype X]

def collision (u : X → D) (v : X → ℂ) :=
  ∑ x, ∑ y, if u x = u y then v x * conj (v y) else 0

theorem split_collision (u : X → D) (v : X → ℂ)
    (S : Finset D) (hs : ∀ x, u x ∈ S) :
    collision u v = ∑ d ∈ S, ((‖∑ x with u x = d, v x‖ ^ 2 : ℝ) : ℂ) := by
  let z (d : D) := ∑ x with u x = d, v x
  have eq (x : X) :
      (∑ y, if u x = u y then v x * conj (v y) else 0) = v x * conj (z (u x)) := by
    unfold z
    rw [map_sum,mul_sum,sum_filter]
    exact sum_congr rfl fun y _ => by rw [show u x = u y ↔ u y = u x from eq_comm]
  rw [collision]
  simp_rw [eq]
  rw [← sum_fiberwise_of_maps_to (fun x _ => hs x) (fun x => v x * conj (z (u x)))]
  refine sum_congr rfl fun d _ => ?_
  calc
    _ = ∑ x with u x = d, v x * conj (z d) := sum_congr rfl fun x hx => by
      rw [(mem_filter.mp hx).2]
    _ = _ := by rw [← sum_mul]; change z d * conj (z d) = _;rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem collision_nn (u : X → D) (v : X → ℂ) :
    0 ≤ (collision u v).re := by
  rw [split_collision u v (univ.image u) (fun x => mem_image_of_mem _ (mem_univ x)),
    Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem collision_bound (u : X → D) (v : X → ℂ)
    (S : Finset D) (hs : ∀ x, u x ∈ S) :
    ‖∑ x, v x‖ ^ 2 ≤ S.card * (collision u v).re := by
  rw [split_collision u v S hs,Complex.re_sum]
  simp only [Complex.ofReal_re]
  rw [← sum_fiberwise_of_maps_to (fun x _ => hs x) v]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun d => ‖∑ x with u x = d, v x‖)

#print axioms collision_bound
#print axioms collision_nn
end Cyclic.Orders.Joint.Pin
end
