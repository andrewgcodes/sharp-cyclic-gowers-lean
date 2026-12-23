import OrdersTestWalk

/-! Every collision of padded walks has a positive phase
correlation. A single Fourier coefficient relative to the
sampling law is large, regardless of the padding size. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]

def Aligned (A : X → Z m) (f : X → ℂ) :=
  ∀ x y, A x = A y → (1:ℝ)/2 ≤ (f x * conj (f y)).re

theorem lower (A : X → Z m) (f : X → ℂ) (h : Aligned A f) :
    (Fintype.card X:ℝ)^2 ≤ (univ.image A).card * (2*(Pin.collision A f).re) := by
  let z := fun _ : X => (1:ℂ)
  have hb := Pin.collision_bound A z (univ.image A) (fun x => mem_image_of_mem _ (mem_univ _))
  have he : ‖∑ x, z x‖ = (Fintype.card X:ℝ) := by simp [z]
  rw [he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Pin.collision,Complex.re_sum,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases ha : A x=A y
  · rw [if_pos ha,if_pos ha]
    simp only [z,map_one,mul_one,Complex.one_re]
    linarith only [h x y ha]
  simp [ha]

variable [Nonempty W]

theorem peak (n : ℕ) (B : W → Z m) (A : X → Z m)
    (g : W → ℂ) (f : X → ℂ) (hb : Function.Injective B) (hg : ∀ w, ‖g w‖ = 1)
    (h : Aligned (position (n:=n) B A) (weight g f))
    (hs : (univ.image (position (n:=n) B A)).card ≤ 2^J*Fintype.card W) :
    ∃ (M : ℕ) (_ : NeZero M) (v : Grid M m),
      ((Fintype.card X:ℝ)^2)^n ≤ 2^(J+1) * (‖wave A f v‖^2)^n := by
  let D := position (n:=n) B A
  let F := weight (n:=n) g f
  obtain ⟨M,hM,hd,he⟩ := order D B
  let hm : NeZero M := ⟨Nat.ne_of_gt hM⟩
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun v : Grid M m => ‖wave A f v‖^2) univ_nonempty
  have hh : (Pin.collision D F).re ≤
      (Fintype.card W:ℝ)*(‖wave A f v‖^2)^n := by
    rw [← parseval D F hd,← pad B g hb hg,← parseval B g he,expect_mul]
    apply expect_le_expect
    intro w _
    rw [show wave D F w = _ from product n B A g f w,norm_mul,norm_pow,mul_pow,← pow_mul ‖wave A f w‖,
      Nat.mul_comm n, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hv _ (mem_univ _)) _)
      (sq_nonneg _)
  have hS : ((univ.image D).card:ℝ) ≤ 2^J*(Fintype.card W:ℝ) := by exact_mod_cast hs
  have hu := (lower D F h).trans (mul_le_mul hS (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg (by norm_num) (Pin.collision_nn D F)) (by positivity))
  unfold Walk at hu
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at hu
  refine ⟨M,hm,v,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card W:ℝ)^2)
  rw [pow_succ]
  convert hu using 1 <;> ring

#print axioms peak
end Cyclic.Orders.Joint.Test
end
