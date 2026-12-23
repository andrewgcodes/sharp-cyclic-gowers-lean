import OrdersDropFlagWeights

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical Pointwise BigOperators ComplexConjugate
set_option autoImplicit false
namespace Cluster
variable {p : ℕ} [NeZero p]

variable (P : Finset (ZMod p)) (F G : ZMod p → ℂ) (τ : ℝ)

def energy (y ξ : ZMod p) : ℝ :=
  τ * ∑ j, σ F j * ‖block F (part P F G τ j) ξ y‖^2

lemma energy_nn (hτ : 0 < τ) (y ξ : ZMod p) : 0 ≤ energy P F G τ y ξ :=
  mul_nonneg hτ.le (sum_nonneg fun _ _ => mul_nonneg (σ_nn _ _) (sq_nonneg _))

lemma compare (hF : Bdd F) (hτ : 0 < τ) (y ξ : ZMod p) :
    τ * ‖block F (keep P F G τ) ξ y‖^2 ≤ energy P F G τ y ξ := by
  rw [←weighted_block P F G τ hτ]
  exact mul_le_mul_of_nonneg_left
    (jensen (σ F) (fun j => block F (part P F G τ j) ξ y) (σ_nn F) (total hF)) hτ.le

lemma energy_bound (hF : Bdd F) (hG : Bdd G) (hτ : 0 < τ) (y : ZMod p) :
    ∑ ξ ∈ P, energy P F G τ y ξ ≤ 1 := by
  unfold energy
  rw [←mul_sum,sum_comm]
  simp_rw [←mul_sum]
  calc
    _ ≤ τ * ∑ j, σ F j * ∑ ρ, ‖part P F G τ j ρ‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (row_bound hF _ _ _) (σ_nn F j)) hτ.le
    _ = ∑ ρ, τ * ∑ j, σ F j * ‖part P F G τ j ρ‖^2 := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ 1 := (sum_le_sum (fun ρ _ => charge P F G τ hτ ρ)).trans (total hG)

lemma energy_sq (hF : Bdd F) (hG : Bdd G) (hτ : 0 < τ) (y : ZMod p) :
    ∑ ξ ∈ P, (energy P F G τ y ξ)^2 ≤ 1 := by
  have h := energy_bound P F G τ hF hG hτ y
  apply le_trans _ h
  apply sum_le_sum
  intro ξ hξ
  have hm := (single_le_sum (f:=energy P F G τ y) (fun i _ =>
    energy_nn P F G τ hτ y i) hξ).trans h
  rw [sq]
  exact mul_le_of_le_one_right (energy_nn _ _ _ _ hτ y ξ) hm

lemma energy_support (ξ u : ZMod p) (hu : u ∉ P-P) :
    hat (fun y => (energy P F G τ y ξ : ℂ)) u = 0 := by
  rw [hat]
  simp only [energy,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul,mul_assoc,expect_sum_comm,
    ←mul_expect]
  apply sum_eq_zero
  intro j _
  have h := block_support F (part P F G τ j) P j ξ u (part_support P F G τ j) hu
  rw [hat] at h
  rw [h,mul_zero,mul_zero]

def discarded (y ξ : ZMod p) :=
  block F (hat G) ξ y - block F (keep P F G τ) ξ y

lemma discard_bound (hG : Bdd G) (hτ : 0 < τ) :
    (𝔼 y, ∑ ξ ∈ P, ‖discarded P F G τ y ξ‖^2) ≤ τ := by
  rw [expect_sum_comm]
  simp only [discarded,block_sub,block_energy]
  rw [sum_comm]
  have ht := mul_le_mul_of_nonneg_right (total hG) hτ.le
  rw [one_mul] at ht
  refine le_trans ?_ ht
  rw [sum_mul]
  apply sum_le_sum
  intro ρ _
  rw [←mul_sum]
  by_cases h : τ ≤ mass P F ρ
  · simp only [Pi.sub_apply,keep,if_pos h,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    exact mul_nonneg (σ_nn _ _) hτ.le
  · simp only [Pi.sub_apply,keep,if_neg h,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (σ_nn _ _)

def pairing (P : Finset (ZMod p)) (H D : ZMod p → ZMod p → ℝ) :=
  𝔼 y, ∑ ξ ∈ P, H y ξ * D y ξ

def power (F G : ZMod p → ℂ) (y ξ : ZMod p) :=
  ‖hat (fun x => F (x+y) * conj (G x)) ξ‖^2

lemma retained (hF : Bdd F) (hG : Bdd G) (hτ : 0 < τ)
    (H : ZMod p → ZMod p → ℝ) (hH : ∀ y ξ, 0 ≤ H y ξ ∧ H y ξ ≤ 1) :
    τ * pairing P H (power F G) ≤ 2*pairing P H (energy P F G τ) + 2*τ*τ := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (discard_bound P F G τ hG hτ) (by positivity : 0 ≤ 2*τ)))
  unfold pairing
  rw [mul_expect,mul_expect,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro y _
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro ξ _
  let a := block F (keep P F G τ) ξ y
  let b := discarded P F G τ y ξ
  have he : power F G y ξ = ‖a+b‖^2 := by
    simp only [a,b,discarded,add_sub_cancel,original,power]
  have hh : ‖a+b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]
  have ht : τ * ‖a‖^2 ≤ energy P F G τ y ξ := compare P F G τ hF hτ _ _
  rw [he]
  change τ*(H y ξ*‖a+b‖^2) ≤ _ + _*‖b‖^2
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hτ.le (hH y ξ).1),
    mul_le_mul_of_nonneg_left ht (hH y ξ).1,
    mul_le_mul_of_nonneg_right (hH y ξ).2 (mul_nonneg hτ.le (sq_nonneg ‖b‖))]

end Cluster
end Cyclic.Orders.Flag
end
