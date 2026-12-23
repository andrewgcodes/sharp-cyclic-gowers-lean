import OrdersGowersExactFourInterfaces
import GowersDirection

/-! Two translation-invariant Cauchy steps with a real-part conclusion.
The positive weights are applied only after the two steps. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Diagonal
variable {X H : Type} [Fintype X] [AddCommGroup H] [Fintype H] {p m : ℕ}


lemma weight_square (w : X → ℝ) (hw : ∀ x, 0 < w x) (h1 : (𝔼 x, w x) = 1)
    (f : X → ℝ) :
    (𝔼 x, w x * f x)^2 ≤ 𝔼 x, w x * (f x)^2 := by
  let a := 𝔼 x, w x * f x
  have h : 0 ≤ 𝔼 x, (w x * f x ^ 2 - (w x * f x) * (2*a) + w x * a^2) := by
    refine expect_nonneg fun x _ => ?_
    convert mul_nonneg (hw x).le (sq_nonneg (f x-a)) using 1
    ring
  rw [expect_add_distrib,expect_sub_distrib,← expect_mul,← expect_mul,h1] at h
  unfold a at h
  linarith only [h]

lemma weight_fourth (w : X → ℝ) (hw : ∀ x, 0 < w x) (h1 : (𝔼 x, w x) = 1)
    (f : X → ℝ) :
    (𝔼 x, w x * f x)^4 ≤ 𝔼 x, w x * (f x)^4 := by
  rw [show 4 = 2*2 from rfl,pow_mul]
  simp only [pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (weight_square w hw h1 f) 2).trans
    (weight_square w hw h1 (fun x => (f x)^2))

variable {K : Type} [AddCommGroup K] [Fintype K]

lemma along (r : K →+ H) (f g : H → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (he : ∀ x t, g (x+r t) = g x) :
    (𝔼 x, f x * g x).re ^ 2 ≤ 𝔼 t, (𝔼 x, delta (r t) f x).re := by
  rw [← Complex.re_expect,direction_sq,Complex.ofReal_re, direction_invariant r _ _ he,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
    (cs_mean _ _ hg)

lemma twice (r s : K →+ H) (f g h : H → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1)
    (hr : ∀ x t, g (x+r t) = g x) (hs : ∀ x t, h (x+s t) = h x) :
    (𝔼 x, f x * h x * g x).re ^ 4 ≤
      𝔼 a, 𝔼 b, (𝔼 x, delta (s b) (delta (r a) f) x).re := by
  have h₁ := along r (fun x => f x * h x) g hg hr
  rw [show 4 = 2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  let F := fun a => (𝔼 x, delta (r a) (fun y => f y*h y) x).re
  have ht : (𝔼 a, F a)^2 ≤ 𝔼 a, (F a)^2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ F (fun _ => (1:ℝ))
  apply ht.trans
  refine expect_le_expect fun a _ => ?_
  have hbound (x) : ‖delta (r a) h x‖ ≤ 1 := by
    rw [delta,norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hh _) (norm_nonneg _) (hh _)
  have hinv (x b) : delta (r a) h (x+s b) = delta (r a) h x := by
    rw [delta,delta,hs,add_right_comm x,hs]
  have he : delta (r a) (fun y => f y*h y) = fun x => delta (r a) f x * delta (r a) h x := by
    funext x
    simp only [delta,map_mul]
    ring
  unfold F
  rw [he]
  exact along s _ _ hbound hinv

#print axioms twice
#print axioms weight_fourth
end Diagonal
end Cyclic.Orders.NearFour.Exact.Test
end
