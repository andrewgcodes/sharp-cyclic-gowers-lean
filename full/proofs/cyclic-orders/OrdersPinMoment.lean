import OrdersPinCollision
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Orthogonality for the chain of matched differences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G : Type} [Fintype X] [AddCommGroup G] {k : ℕ}

def letters (x : X → G) := (univ.image x) - (univ.image x)

def tag (k : ℕ) (x : X → G) (u : X × (Fin k → X)) : Fin k → letters x :=
  fun i => ⟨x (u.2 i) - x u.1,mem_sub.mpr
    ⟨_,mem_image_of_mem _ (mem_univ _),_,mem_image_of_mem _ (mem_univ _),rfl⟩⟩

def weight (f : X → ℂ) (g : Fin k → X → ℂ) (u : X × (Fin k → X)) :=
  f u.1 * ∏ i, g i (u.2 i)

def coeff (x : X → G) (g : X → ℂ) (d : G) :=
  ∑ a, ∑ b, if x a - x b = d then g a * conj (g b) else 0

def count (x : X → G) (d : G) : ℝ :=
  ∑ a, ∑ b, if x a - x b = d then (1:ℝ) else 0

theorem count_nn (x : X → G) (d : G) : 0 ≤ count x d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma sum_weight (f : X → ℂ) (g : Fin k → X → ℂ) :
    (∑ u, weight f g u) = (∑ a, f a) * ∏ i, ∑ a, g i a := by
  simp only [weight,Fintype.sum_prod_type,← mul_sum,← sum_mul, Fintype.prod_sum]

lemma eq_tag (x : X → G) (a b : X) (u v : Fin k → X) :
    tag k x (a,u) = tag k x (b,v) ↔ ∀ i, x (u i) - x (v i) = x a - x b := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [Subtype.ext_iff]
  change x (u i) - x a = x (v i) - x b ↔ _
  rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm (x (v i))]

theorem factor (x : X → G) (f : X → ℂ) (g : Fin k → X → ℂ) :
    collision (tag k x) (weight f g) =
      ∑ a, ∑ b, (f a * conj (f b)) * ∏ i, coeff x (g i) (x a - x b) := by
  unfold collision
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold coeff
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [eq_tag]
  split
  next h =>
    simp only [h,if_true,weight,map_mul,map_prod,prod_mul_distrib]
    ring
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi]),mul_zero]

end Cyclic.Orders.Joint.Pin
end
