import OrdersQuantDefs

/-! Quantitative bookkeeping for two evaluations of a composition.
The same radius controls both outputs and multiplies the original
perturbation in the difference bound. -/

noncomputable section
namespace Cyclic.Orders.Nil
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

namespace Tri.Quant
variable {B ε R : ℝ} {k a n : ℕ}

structure PairBound (ε R : ℝ) (x y : Vec d) : Prop where
  left : ‖x‖ ≤ R
  right : ‖y‖ ≤ R
  diff : ‖x-y‖ ≤ R*ε

structure BoxLip (B : ℝ) (k : ℕ) (f : Vec d → Vec e) : Prop where
  zero : f 0 = 0
  lip : ∀ R : ℝ, 1 ≤ R → ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖f x - f y‖ ≤ B * R^k * ‖x-y‖

namespace BoxLip
variable {f : Vec d → Vec e}

lemma mono (hf : BoxLip B k f) {A : ℝ} (hA : B ≤ A) {l : ℕ} (hkl : k ≤ l)
    (hp : 0 ≤ B) : BoxLip A l f := by
  refine ⟨hf.zero,fun R hR x y hx hy => (hf.lip R hR x y hx hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hA (pow_le_pow_right₀ hR hkl) (pow_nonneg (zero_le_one.trans hR) _)
      (hp.trans hA)) (norm_nonneg _)

lemma bound (hf : BoxLip B k f) (hB : 1 ≤ B) (hR : 1 ≤ R) {x : Vec d} (hx : ‖x‖ ≤ R) :
    ‖f x‖ ≤ B*R^(k+1) := by
  have hr := zero_le_one.trans hR
  have h := hf.lip R hR x 0 hx (by simpa using hr)
  rw [hf.zero,sub_zero,sub_zero] at h
  rw [_root_.pow_succ,← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (zero_le_one.trans hB) (pow_nonneg hr _)))

lemma unit (hf : BoxLip B k f) {x : Vec d} (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ B * ‖x‖ := by
  have h := hf.lip 1 le_rfl x 0 hx (by simp)
  rwa [hf.zero,sub_zero,sub_zero,one_pow,mul_one] at h

end BoxLip

namespace PairBound
variable {x y z w : Vec d}

lemma same (hε : 0 ≤ ε) (hx : ‖x‖ ≤ 1) : PairBound ε 1 x x :=
  ⟨hx,hx,by simpa using hε⟩

lemma zero_right (hx : ‖x‖ ≤ 1) : PairBound ‖x‖ 1 x 0 :=
  ⟨hx,by simp,by simp⟩

lemma mono (h : PairBound ε R x y) {S : ℝ} (hrs : R ≤ S) (hε : 0 ≤ ε) :
    PairBound ε S x y :=
  ⟨h.left.trans hrs,h.right.trans hrs,h.diff.trans (mul_le_mul_of_nonneg_right hrs hε)⟩

lemma apply {f : Vec d → Vec e} (h : PairBound ε R x y) (hf : BoxLip B k f)
    (hB : 1 ≤ B) (hR : 1 ≤ R) : PairBound ε (B*R^(k+1)) (f x) (f y) := by
  refine ⟨hf.bound hB hR h.left,hf.bound hB hR h.right,?_⟩
  have h₀ : 0 ≤ B * R^k :=
    mul_nonneg (zero_le_one.trans hB) (pow_nonneg (zero_le_one.trans hR) _)
  rw [_root_.pow_succ,← mul_assoc B, mul_assoc]
  exact (hf.lip R hR x y h.left h.right).trans (mul_le_mul_of_nonneg_left h.diff h₀)

lemma mul (h : PairBound ε R x y) (g : PairBound ε R z w)
    (hG : G.ChartBound B) (hR : 1 ≤ R) :
    PairBound ε (B*R^(G.step+1)) (G.mul x z) (G.mul y w) := by
  refine ⟨hG.mul_bound R hR x z h.left g.left,hG.mul_bound R hR y w h.right g.right,?_⟩
  have h₀ : 0 ≤ B * R^G.step :=
    mul_nonneg (zero_le_one.trans hG.one) (pow_nonneg (zero_le_one.trans hR) _)
  rw [_root_.pow_succ,← mul_assoc B,mul_assoc]
  exact (hG.mul R hR x z y w h.left g.left h.right g.right).trans
    (mul_le_mul_of_nonneg_left (max_le h.diff g.diff) h₀)

lemma inv (h : PairBound ε R x y) (hG : G.ChartBound B) (hR : 1 ≤ R) :
    PairBound ε (B*R^(G.step+1)) (G.inv x) (G.inv y) :=
  h.apply (f:=G.inv) ⟨G.inv_zero,hG.inv⟩ hG.one hR

end PairBound

def exponent (a k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => a + exponent a k i * (k+1)

theorem exponent_le : exponent a k n ≤ exponent a k (n+1) := by
  rw [exponent,Nat.mul_succ]
  omega

theorem exponent_step (x : ℝ) :
    x ^ exponent a k (n+1) = x^a * (x ^ exponent a k n)^(k+1) := by
  rw [exponent,pow_add,pow_mul]

#print axioms PairBound.mul
#print axioms PairBound.apply
end Tri.Quant
end Cyclic.Orders.Nil
end
