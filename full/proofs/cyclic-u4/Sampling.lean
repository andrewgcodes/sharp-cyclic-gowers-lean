import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace CyclicSampling

open Finset
variable {I A B G : Type*}

theorem uniform [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (p : A → B) (hp : ∀ x y, p (x + y) = p x + p y) (hs : Function.Surjective p)
    (f : B → ℝ) :
    (Fintype.card B : ℝ) * (∑ a, f (p a)) = (Fintype.card A : ℝ) * ∑ b, f b := by
  have shift (b : B) : ∑ a, f (p a + b) = ∑ a, f (p a) := by
    obtain ⟨c, rfl⟩ := hs b
    simpa only [Equiv.coe_addRight, hp] using
      Equiv.sum_comp (Equiv.addRight c) (fun a => f (p a))
  have tr (a : A) : ∑ b, f (p a + b) = ∑ b, f b :=
    Equiv.sum_comp (Equiv.addLeft (p a)) f
  have h : (∑ b, ∑ a, f (p a + b)) = ∑ a, ∑ b, f (p a + b) := sum_comm
  simpa only [shift, tr, sum_const, card_univ, nsmul_eq_mul] using h

variable [DecidableEq I] [AddCommGroup G]

def sample (s : Finset I) (x : I → G) : G := ∑ i ∈ s, x i

omit [DecidableEq I] in
lemma sample_add (s : Finset I) (x y : I → G) :
    sample s (x + y) = sample s x + sample s y := by
  simp [sample, sum_add_distrib]

def pulse (i : I) (a : G) : I → G := fun j => if i = j then a else 0

lemma sample_pulse (s : Finset I) (i : I) (a : G) :
    sample s (pulse i a) = if i ∈ s then a else 0 := by
  unfold sample pulse
  exact sum_ite_eq s i (fun _ => a)

lemma sample_surj (s : Finset I) (hs : s.Nonempty) :
    Function.Surjective (sample (G := G) s) := by
  obtain ⟨i, hi⟩ := hs
  intro a
  exact ⟨pulse i a, by simp only [sample_pulse, hi, if_true]⟩

lemma pivot (s t : Finset I) (hst : ¬s ⊆ t) (ht : t.Nonempty) (a b : G) :
    ∃ x, sample s x = a ∧ sample t x = b := by
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hst
  obtain ⟨j, hj⟩ := ht
  refine ⟨pulse i (a - sample s (pulse j b)) + pulse j b, ?_, ?_⟩
  · rw [sample_add, sample_pulse, if_pos hi, sub_add_cancel]
  · rw [sample_add, sample_pulse, if_neg hi', zero_add, sample_pulse, if_pos hj]

lemma pair_surj (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hne : s ≠ t) :
    Function.Surjective (fun x : I → G => (sample s x, sample t x)) := by
  rintro ⟨a,b⟩
  by_cases h : s ⊆ t
  · obtain ⟨x, hx, hy⟩ := pivot t s (fun h' => hne (Subset.antisymm h h')) hs b a
    exact ⟨x, Prod.ext hy hx⟩
  · obtain ⟨x, hx, hy⟩ := pivot s t h ht a b
    exact ⟨x, Prod.ext hx hy⟩

variable [Fintype I] [Fintype G]

theorem pair_uniform (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hne : s ≠ t)
    (f : G × G → ℝ) :
    (Fintype.card (G × G) : ℝ) * (∑ x : I → G, f (sample s x, sample t x)) =
    (Fintype.card (I → G) : ℝ) * ∑ y, f y := by
  apply uniform (fun x : I → G => (sample s x, sample t x)) _ (pair_surj s t hs ht hne)
  intro x y
  exact Prod.ext (sample_add s x y) (sample_add t x y)

lemma off_diag (s t : Finset I) (hs : s.Nonempty) (ht : t.Nonempty) (hne : s ≠ t)
    (f : G → ℝ) (hz : ∑ g, f g = 0) :
    (∑ x : I → G, f (sample s x) * f (sample t x)) = 0 := by
  have h := pair_uniform s t hs ht hne (fun y : G × G => f y.1 * f y.2)
  rw [Fintype.sum_prod_type] at h
  simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))

theorem variance_sum (S : Finset (Finset I)) (hS : ∀ s ∈ S, s.Nonempty)
    (f : G → ℝ) (hz : ∑ g, f g = 0) :
    (Fintype.card G : ℝ) * (∑ x : I → G, (∑ s ∈ S, f (sample s x)) ^ 2) =
    S.card * ((Fintype.card (I → G) : ℝ) * ∑ g, f g ^ 2) := by
  have h (s : Finset I) (hs : s ∈ S) :
      (∑ t ∈ S, ∑ x : I → G, f (sample s x) * f (sample t x)) =
      ∑ x : I → G, f (sample s x) ^ 2 := by
    rw [sum_eq_single_of_mem s hs]
    · simp only [sq]
    · exact fun t ht hne => off_diag s t (hS s hs) (hS t ht) (Ne.symm hne) f hz
  have swap (s : Finset I) (hs : s ∈ S) :
      (∑ x : I → G, ∑ t ∈ S, f (sample s x) * f (sample t x)) =
      ∑ x : I → G, f (sample s x) ^ 2 := by
    rw [Finset.sum_comm, h s hs]
  simp only [sq, sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  let c := (Fintype.card (I → G) : ℝ) * ∑ g, f g * f g
  have e : (S.card : ℝ) * c = ∑ _s ∈ S, c := by simp [nsmul_eq_mul]
  rw [e]
  refine sum_congr rfl ?_
  intro s hs
  rw [swap s hs]
  simpa only [sq] using (uniform (sample (G := G) s) (sample_add s)
    (sample_surj s (hS s hs)) (fun g => f g * f g))

#print axioms pair_uniform
#print axioms variance_sum

end CyclicSampling
