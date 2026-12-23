import OrdersControlNearFourBound

/-! Uniform estimates for low Newton coefficients and chart changes. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open scoped ContDiff
variable {B R : ℝ} {d e a b n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Period Tri.Quant
namespace Bound

lemma box {u : Vec d → Vec e} (hu : Bound B a u) (hz : u 0 = 0) :
    BoxLip (B^a) a u := by
  refine ⟨hz,fun r hr x y hx hy => ?_⟩
  rw [← mul_pow]
  exact hu.lip hr hx hy

lemma post {u : Vec d → Vec e} (hu : Bound B a u)
    {v : Vec e → Vec n} (hv : BoxLip (B^b) 3 v) (hs : ContDiff ℝ ∞ v) (hb : 4 ≤ B) :
    Bound B (b+a*4) (fun x => v (u x)) := by
  have hp : 1 ≤ B := by linarith
  have hq := one_le_pow₀ hp (n := b)
  have ht (r : ℝ) (hr : 1 ≤ r) : B^b * ((B*r)^a)^4 ≤ (B*r)^(b+a*4) := by
    have h₁ : 1 ≤ B*r := by linarith [major hb hr]
    rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_right (by linarith) hr) _) (by positivity)
  refine ⟨hs.comp hu.smooth,?_,?_⟩
  · intro r x hr hx
    have h₁ : 1 ≤ B*r := by linarith [major hb hr]
    exact (hv.bound hq (one_le_pow₀ h₁) (hu.size hr hx)).trans (ht _ hr)
  intro r x y hr hx hy
  have h₁ : 1 ≤ B*r := by linarith [major hb hr]
  refine (hv.lip _ (one_le_pow₀ h₁) _ _ (hu.size hr hx) (hu.size hr hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hu.lip hr hx hy) (by positivity)).trans ?_
  rw [← mul_assoc,mul_assoc (B^b),← pow_succ]
  exact mul_le_mul_of_nonneg_right (ht _ hr) (norm_nonneg _)

lemma number (hb : 4 ≤ B) (hn : n ≤ 4) : Bound B 1 (fun _ : Vec d => (n:ℝ)) := by
  apply const _ _ hb
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 4) hb

lemma binomial {f : Vec d → ℝ} (hf : Bound B a f) (ha : 1 ≤ a)
    (hb : 4 ≤ B) (hn : n ≤ 3) :
    Bound B (1+3*(a+4)) (fun x => bin n (f x)) := by
  suffices ∀ j, j ≤ 3 → Bound B (1+j*(a+4)) (fun x => bin j (f x)) from
    (this n hn).mono hb (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  intro j hj
  induction j with
  | zero =>
    simp only [bin_zero,zero_mul,Nat.add_zero]
    exact const _ (by simp; linarith) hb
  | succ j ih =>
    have h₁ := hf.sub ((number (d := d) (n := j) hb (by omega)).mono hb ha) hb
    have h₂ := (ih (by omega)).mul h₁ hb
    have h₃ : ‖((j:ℝ)+1)⁻¹‖ ≤ B := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (inv_le_one_of_one_le₀ (by simp)).trans (by linarith)
    simp only [bin_succ,div_eq_mul_inv]
    rw [Nat.succ_mul]
    exact (h₂.mul (const _ h₃ hb) hb).mono hb (by omega)

lemma newton {f : Vec d → ℝ → ℝ} (hf : ∀ j : ℕ, j ≤ 3 → Bound B a (fun x => f x j))
    (hb : 4 ≤ B) (hn : n ≤ 3) : Bound B (a+3) (fun x => coeff (f x) n) := by
  suffices ∀ (l : ℕ) {c : ℕ} (g : Vec d → ℝ → ℝ),
      (∀ j : ℕ, j ≤ l → Bound B c (fun x => g x j)) →
      Bound B (c+l) (fun x => coeff (g x) l) from
    (this n f (fun j hj => hf j (hj.trans hn))).mono hb (by omega)
  intro l
  induction l with
  | zero =>
    intro c g hg
    simpa only [Nat.cast_zero,coeff,add_zero] using! hg 0 le_rfl
  | succ l ih =>
    intro c g hg
    rw [show c+l.succ = c+1+l by omega]
    apply ih (fun x => delta (g x))
    intro j hj
    simpa only [Nat.cast_add,Nat.cast_one,delta] using!
      (hg (j+1) (by omega)).sub (hg j (by omega)) hb

#print axioms post
#print axioms binomial
#print axioms newton
end Bound
end Clock
end Cyclic.Orders.NearFour
end
