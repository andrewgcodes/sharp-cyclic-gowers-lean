import OrdersControlNearFourDefs
import OrdersDenomQuantRetract

/-! Polynomial bounds that compose at a fixed number of stages.
All input and output vectors use the maximum norm. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open scoped ContDiff
variable {B R : ℝ} {d e a b n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]


structure Bound (B : ℝ) (a : ℕ) (f : Vec d → V) : Prop where
  smooth : ContDiff ℝ ∞ f
  size : ∀ {R : ℝ} {x : Vec d}, 1 ≤ R → ‖x‖ ≤ R → ‖f x‖ ≤ (B*R)^a
  lip : ∀ {R : ℝ} {x y : Vec d}, 1 ≤ R → ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖f x - f y‖ ≤ (B*R)^a * ‖x-y‖

namespace Bound
variable {f g : Vec d → V} {u : Vec d → Vec e}

lemma major (hb : 4 ≤ B) (hr : 1 ≤ R) : 4 ≤ B*R :=
  hb.trans (le_mul_of_one_le_right (by linarith) hr)

lemma mono (hf : Bound B a f) (hb : 4 ≤ B) (hab : a ≤ b) : Bound B b f := by
  refine ⟨hf.smooth,fun hr hx => (hf.size hr hx).trans ?_,
    fun hr hx hy => (hf.lip hr hx hy).trans ?_⟩
  · exact pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 4).trans (major hb hr)) hab
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 4).trans (major hb hr)) hab) (norm_nonneg _)

lemma const (c : V) (hc : ‖c‖ ≤ B) (hb : 4 ≤ B) : Bound B 1 (fun _ : Vec d => c) := by
  refine ⟨contDiff_const,fun hr _ => ?_,fun hr _ _ => ?_⟩
  · rw [pow_one]
    exact hc.trans (le_mul_of_one_le_right (by linarith) hr)
  rw [sub_self,norm_zero,pow_one]
  exact mul_nonneg (by linarith [major hb hr]) (norm_nonneg _)

lemma identity (hb : 4 ≤ B) : Bound B 1 (id : Vec d → Vec d) := by
  refine ⟨contDiff_id,fun hr hx => ?_,fun hr _ _ => ?_⟩
  · rw [pow_one]
    exact hx.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  rw [pow_one]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [major hb hr])

lemma get (hu : Bound B a u) (i : Fin e) : Bound B a (fun x => u x i) :=
  ⟨(contDiff_apply ℝ ℝ i).comp hu.smooth,fun hr hx => (norm_le_pi_norm _ i).trans (hu.size hr hx),
    fun hr hx hy => (norm_le_pi_norm (_ - _ : Vec e) i).trans (hu.lip hr hx hy)⟩

lemma vec (hb : 4 ≤ B) (h : ∀ i, Bound B a (fun x => u x i)) : Bound B a u := by
  refine ⟨contDiff_pi.mpr (fun i => (h i).smooth),?_,?_⟩
  · intro R x hr hx
    exact (pi_norm_le_iff_of_nonneg (pow_nonneg (by linarith [major hb hr]) _)).mpr
      fun i => (h i).size hr hx
  intro R x y hr hx hy
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg (by linarith [major hb hr]) _)
    (norm_nonneg _))).mpr fun i => (h i).lip hr hx hy

lemma sum_bound (hb : 4 ≤ B) (hr : 1 ≤ R) (k : ℕ) (hk : (k:ℝ) ≤ 4) :
    (k:ℝ) * (B*R)^a ≤ (B*R)^(a+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hk.trans (major hb hr))
    (pow_nonneg (by linarith [major hb hr]) _)

lemma add (hf : Bound B a f) (hg : Bound B a g) (hb : 4 ≤ B) :
    Bound B (a+1) (fun x => f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth,fun hr hx => ?_,fun hr hx hy => ?_⟩
  · have ht := sum_bound (a := a) hb hr 2 (by norm_num)
    push_cast at ht
    rw [two_mul] at ht
    exact (norm_add_le _ _).trans ((add_le_add (hf.size hr hx) (hg.size hr hx)).trans ht)
  rw [add_sub_add_comm]
  have ht := sum_bound (a := a) hb hr 2 (by norm_num)
  push_cast at ht
  rw [two_mul] at ht
  refine (norm_add_le _ _).trans ((add_le_add (hf.lip hr hx hy) (hg.lip hr hx hy)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

lemma neg (hf : Bound B a f) : Bound B a (fun x => -f x) := by
  refine ⟨hf.smooth.neg,fun hr hx => ?_,fun hr hx hy => ?_⟩
  · rw [norm_neg];exact hf.size hr hx
  rw [neg_sub_neg,norm_sub_rev];exact hf.lip hr hx hy

lemma sub (hf : Bound B a f) (hg : Bound B a g) (hb : 4 ≤ B) :
    Bound B (a+1) (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg hb

lemma sum {z : Fin n → Vec d → ℝ} (hz : ∀ i, Bound B a (z i)) (hb : 4 ≤ B) (hn : n ≤ 4) :
    Bound B (a+1) (fun x => ∑ i, z i x) := by
  refine ⟨ContDiff.sum (fun i _ => (hz i).smooth),?_,?_⟩
  · intro R x hr hx
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (hz i).size hr hx)).trans ?_)
    simpa using sum_bound (a := a) hb hr n (by exact_mod_cast hn)
  intro R x y hr hx hy
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (hz i).lip hr hx hy)).trans ?_)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right (sum_bound (a := a) hb hr n
    (by exact_mod_cast hn)) (norm_nonneg (x-y))

lemma mul {p q : Vec d → ℝ} (hp : Bound B a p) (hq : Bound B b q) (hb : 4 ≤ B) :
    Bound B (a+b+1) (fun x => p x * q x) := by
  refine ⟨hp.smooth.mul hq.smooth,?_,?_⟩
  · intro R x hr hx
    have h₁ : 1 ≤ B*R := by linarith [major hb hr]
    rw [norm_mul]
    refine (mul_le_mul (hp.size hr hx) (hq.size hr hx) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h₁ (Nat.le_succ _)
  intro R x y hr hx hy
  have h₀ : 0 ≤ B*R := by linarith [major hb hr]
  have ht := sum_bound (a := a+b) hb hr 2 (by norm_num)
  push_cast at ht
  rw [two_mul,pow_add] at ht
  rw [show p x*q x-p y*q y = (p x-p y)*q x+p y*(q x-q y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add
    (mul_le_mul (hp.lip hr hx hy) (hq.size hr hx) (norm_nonneg _) (by positivity))
    (mul_le_mul (hp.size hr hy) (hq.lip hr hx hy) (norm_nonneg _) (by positivity))).trans
    (by convert mul_le_mul_of_nonneg_right ht (norm_nonneg (x-y)) using 1;ring)

end Bound
end Clock
end Cyclic.Orders.NearFour
end
