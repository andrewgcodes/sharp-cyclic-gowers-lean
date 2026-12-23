import OrdersFibreNearFourChannelDefs

/-! Replace every character by the representative of its class at the
translation parameter only. Parseval controls the error in the second
moment. The pointwise fourth power needs only the trivial sup bound
on the part where this error dominates. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Channel
open Fourier
variable {G : Type} [Fintype G] [AddCommGroup G]
  {S : Finset (Fourier.Char G)} {n m : ℕ}

variable {X : Type} [DecidableEq X] {K δ : ℝ} (S : Finset (Fourier.Char G))
  (u : Fourier.Char G → X)

def classes (z : G) :=
  ∑ a ∈ S.image u, power (S.filter (fun x => u x = a)) z

omit [Fintype G] in
lemma classes_nn (z : G) : 0 ≤ classes S u z :=
  sum_nonneg fun _ _ => power_nonneg _ _

lemma classes_total : ∑ z, classes S u z = (Fintype.card G:ℝ)*S.card := by
  unfold classes
  rw [sum_comm]
  simp only [total_power,← mul_sum]
  have h (x) (hx : x ∈ S) : u x ∈ S.image u := mem_image_of_mem u hx
  have he := sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))
  simpa using congrArg (fun t : ℝ => (Fintype.card G:ℝ)*t) he

def repr (a : X) : Fourier.Char G :=
  if ha : a ∈ S.image u then (mem_image.mp ha).choose else 0

omit [Fintype G] in
lemma repr_spec {x : Fourier.Char G} (hx : x ∈ S) :
    repr S u (u x) ∈ S ∧ u (repr S u (u x)) = u x := by
  have h := mem_image_of_mem u hx
  rw [repr,dif_pos h]
  exact (mem_image.mp h).choose_spec

def part (w z : G) :=
  ∑ x ∈ S, conj (repr S u (u x) w) * x z

def residue (w z : G) := signal S (z-w) - part S u w z

lemma part_sq (hu : ((S.image u).card:ℝ) ≤ K) (w z : G) :
    ‖part S u w z‖^2 ≤ K * classes S u z := by
  have h (x) (hx : x ∈ S) : u x ∈ S.image u := mem_image_of_mem u hx
  have he : part S u w z =
      ∑ a ∈ S.image u, conj (repr S u a w) * signal (S.filter (fun x => u x = a)) z := by
    rw [part,← sum_fiberwise_of_maps_to h (fun x => conj (repr S u (u x) w) * x z)]
    refine sum_congr rfl fun a _ => ?_
    rw [signal,mul_sum]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul,Complex.norm_conj,AddChar.norm_apply,one_mul]
  apply (sqsum _ _).trans
  exact mul_le_mul_of_nonneg_right hu (classes_nn S u z)

lemma coeff_le {x y : Fourier.Char G} {w : G} (h : ‖(x-y) w - 1‖ ≤ δ) :
    ‖conj (x w) - conj (y w)‖ ≤ δ := by
  have hy : y w * conj (y w) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply,one_pow,Complex.ofReal_one]
  rw [← map_sub,Complex.norm_conj]
  rw [AddChar.sub_apply,AddChar.map_neg_eq_conj,← hy,← sub_mul,norm_mul,
    Complex.norm_conj,AddChar.norm_apply,mul_one] at h
  exact h

lemma error_sq (w : G)
    (he : ∀ x ∈ S, ∀ y ∈ S, u x = u y → ‖(x-y) w - 1‖ ≤ δ) :
    ∑ z, ‖residue S u w z‖^2 ≤ (Fintype.card G:ℝ)*S.card*δ^2 := by
  let a := fun x : Fourier.Char G => conj (x w) - conj (repr S u (u x) w)
  have hh (z : G) : residue S u w z = poly S a z := by
    rw [residue,part,signal,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [sub_eq_add_neg z w,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
    unfold a
    ring
  simp only [hh]
  rw [parseval,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  obtain ⟨hr,heq⟩ := repr_spec S u hx
  exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le (he x hx _ hr heq.symm)) _

lemma fourth_split (hu : ((S.image u).card:ℝ) ≤ K) (w z : G) :
    (power S (z-w))^2 ≤ 16*K^2*(classes S u z)^2 +
      4*(S.card:ℝ)^2*‖residue S u w z‖^2 := by
  let v := signal S (z-w)
  let a := part S u w z
  let b := residue S u w z
  have hh : ‖v‖ ≤ ‖a‖ + ‖b‖ := by
    simpa only [b,residue,a,v,add_sub_cancel] using norm_add_le a b
  rcases le_total ‖b‖ ‖a‖ with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h₁ : ‖v‖ ≤ 2 * ‖a‖ := by linarith
    have h₂ : ‖v‖^2 ≤ 4 * (K * classes S u z) := by
      have h₀ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      have h₃ : ‖a‖^2 ≤ K * classes S u z := part_sq S u hu w z
      nlinarith only [h₀,h₃]
    exact (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (by positivity)
    have h₁ : ‖v‖ ≤ 2 * ‖b‖ := by linarith
    have h₂ : ‖v‖^2 ≤ 4 * ‖b‖^2 := by
      simpa only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [sq]
    exact (mul_le_mul (power_bound S (z-w)) h₂ (sq_nonneg _) (sq_nonneg _)).trans_eq
      (by unfold b; ring)

#print axioms error_sq
#print axioms fourth_split
end Channel
end Cyclic.Orders.NearFour
end
