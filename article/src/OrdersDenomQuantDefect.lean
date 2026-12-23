import OrdersDenomQuantPair
import OrdersDenomMatrixMetric

/-! Quantitative lattice detection for a retraction. The auxiliary
lattice element is compared to its exact projection at displacement
zero, before the retraction is applied. -/

noncomputable section
namespace Cyclic.Orders.Nil
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

namespace Tri.Quant
variable {B ε R : ℝ} {k a n : ℕ}

open Retraction

def radius (B : ℝ) (a n : ℕ) := B ^ exponent a a n

lemma radius_one (hB : 1 ≤ B) (a n : ℕ) : 1 ≤ radius B a n := one_le_pow₀ hB

lemma radius_zero (B : ℝ) (a : ℕ) : radius B a 0 = 1 := by rw [radius,exponent,pow_zero]

lemma radius_mono (hB : 1 ≤ B) (a n : ℕ) : radius B a n ≤ radius B a (n+1) :=
  pow_le_pow_right₀ hB exponent_le

lemma radius_next (B : ℝ) (a n : ℕ) :
    radius B a (n+1) = B^a * (radius B a n)^(a+1) := exponent_step _

lemma radius_le (hB : 1 ≤ B) (hk : k ≤ a) (n : ℕ) :
    B^a * (radius B a n)^(k+1) ≤ radius B a (n+1) := by
  rw [radius_next]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (radius_one hB a n) (Nat.add_le_add_right hk 1))
    (pow_nonneg (zero_le_one.trans hB) _)

namespace PairBound
variable {x y u v : Vec d}

lemma advance (h : PairBound ε (radius B a n) x y) (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    PairBound ε (radius B a (n+1)) x y := h.mono (radius_mono hB a n) hε

lemma mapped {f : Vec d → Vec e} (h : PairBound ε (radius B a n) x y) (hB : 1 ≤ B)
    (hf : BoxLip (B^a) a f) : PairBound ε (radius B a (n+1)) (f x) (f y) := by
  rw [radius_next]
  exact h.apply hf (one_le_pow₀ hB) (radius_one hB _ _)

lemma product (h : PairBound ε (radius B a n) x y) (g : PairBound ε (radius B a n) u v)
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hG : G.ChartBound (B^a)) (hk : G.step ≤ a) :
    PairBound ε (radius B a (n+1)) (G.mul x u) (G.mul y v) :=
  (h.mul g hG (radius_one hB _ _)).mono (radius_le hB hk n) hε

lemma inverse (h : PairBound ε (radius B a n) x y)
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hG : G.ChartBound (B^a)) (hk : G.step ≤ a) :
    PairBound ε (radius B a (n+1)) (G.inv x) (G.inv y) :=
  (h.inv hG (radius_one hB _ _)).mono (radius_le hB hk n) hε

end PairBound

variable {φ : G.Hom J} {L : Vec e → Vec d}

theorem defect_bound (hB : 1 ≤ B) (hJ : J.ChartBound (B^a)) (hk : J.step ≤ a)
    (hφ : BoxLip (B^a) a φ.toFun) (hL : BoxLip (B^a) a L)
    (h : Retraction φ L) {x y : Vec d} {b : Vec e}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖defect φ L (move φ x y b)‖ ≤ radius B a 6 * ‖b‖ := by
  have he := norm_nonneg b
  have h₁ (z : Vec d) (hz : ‖z‖ ≤ 1) :
      PairBound ‖b‖ (radius B a 1) (φ.toFun z) (φ.toFun z) := by
    apply PairBound.mapped (n := 0) _ hB hφ
    rw [radius_zero]
    exact PairBound.same he hz
  have h₂ : PairBound ‖b‖ (radius B a 0) b 0 := by
    rw [radius_zero]
    exact PairBound.zero_right hb
  have h₃ := (h₂.advance hB he).product (h₁ x hx) hB he hJ hk
  have h₄ : PairBound ‖b‖ (radius B a 3) (move φ x y b) (move φ x y 0) :=
    ((h₁ y hy).inverse hB he hJ hk).product h₃ hB he hJ hk
  have h₅ := (h₄.inverse hB he hJ hk).advance hB he
  have h₆ := (h₄.mapped hB hL).mapped hB hφ
  have h₇ : PairBound ‖b‖ (radius B a 6)
      (defect φ L (move φ x y b)) (defect φ L (move φ x y 0)) :=
    h₅.product h₆ hB he hJ hk
  have hz : defect φ L (move φ x y 0) = 0 := by
    rw [move,J.zero_mul,← φ.inv,← φ.mul,defect,h.left,J.inv_mul]
  simpa only [hz,sub_zero] using h₇.diff

#print axioms defect_bound
end Tri.Quant
end Cyclic.Orders.Nil
end
