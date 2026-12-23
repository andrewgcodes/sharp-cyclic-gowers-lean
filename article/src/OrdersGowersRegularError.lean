import OrdersGowersRegularSlot

/-! Losses for a finite menu of tests. The net error and exceptional
term are combined before opening the base of a cube. Only their mean is
used to bound the residual's mean absolute value. -/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}


def error (s : ℕ) (δ η : ℝ) : ℝ := min (δ^(2^s)/8) (min (η/16) (1/2))

lemma error_pos (s : ℕ) (hδ : 0 < δ) (hη : 0 < η) : 0 < error s δ η := by
  unfold error
  positivity

section
variable {X : Type} [Fintype X] [Nonempty X] {f g e r u v : X → ℂ}

lemma net_error (h : ∀ x, ‖u x-g x‖ ≤ ε) (he : (𝔼 x, ‖e x‖) ≤ ε) :
    (𝔼 x, ‖u x-g x + e x‖) ≤ 2*ε := by
  apply le_trans (expect_le_expect (s := univ) fun x _ => norm_add_le (u x-g x) (e x))
  rw [expect_add_distrib,two_mul]
  exact add_le_add (expect_le univ_nonempty fun x _ => h x) he

lemma residual_mean (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hd : ∀ x, f x = g x + e x + r x) (he : (𝔼 x, ‖e x‖) ≤ 1) :
    (𝔼 x, ‖r x‖) ≤ 3 := by
  have h (x) : ‖r x‖ ≤ 2 + ‖e x‖ := by
    have heq : r x = f x - g x - e x := by rw [hd x]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans ((add_le_add (hf x) (hg x)).trans_eq (by norm_num))) _)
  apply le_trans (expect_le_expect (s := univ) fun x _ => h x)
  rw [expect_add_distrib,Fintype.expect_const]
  linarith

omit [Nonempty X] in
lemma correlation_small (hv : ∀ x, ‖v x‖ ≤ 1) (e : X → ℂ) :
    ‖correlation e v‖ ≤ 𝔼 x, ‖e x‖ := by
  unfold correlation
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le_expect
  intro x _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_right (norm_nonneg _) (hv _)

omit [Nonempty X] in
lemma correlation_lower (hv : ∀ x, ‖v x‖ ≤ 1)
    (hd : ∀ x, f x = g x + e x + r x)
    (he : (𝔼 x, ‖e x‖) ≤ η/8) (hr : ‖correlation r v‖ ≤ η/8)
    (hg : η/2 - η/16 ≤ ‖correlation g v‖) : η/8 ≤ ‖correlation f v‖ := by
  have hc := (correlation_small hv e).trans he
  have hsum : correlation g v = correlation f v - correlation e v - correlation r v := by
    simp only [correlation,hd,add_mul,expect_add_distrib]
    abel
  have ht := (norm_sub_le (correlation f v - correlation e v) (correlation r v)).trans
    (add_le_add (norm_sub_le _ _) hr)
  rw [hsum] at hg
  linarith [norm_nonneg (correlation r v)]

end

variable [NeZero p] {A : Stage s} {u : ZMod p → Vec A.d}

lemma high (hδ : 0 < δ) {Q : Demand A} (ht : Q.tol ≤ (δ/4)^(2^s))
    (hb : Balanced Q u) {F : A.G.Readout} (hF : F ∈ Q.cubes)
    (he : δ/2 ≤ Gowers.U s (pull A.G u F)) :
    (δ/4)^(2^s) ≤ ‖A.G.meanCube s F‖ := by
  have hu := norm_sub_norm_le (empirical s (pull A.G u F)) (A.G.meanCube s F)
  rw [norm_sub_rev,empirical_pow] at hu
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ δ/2) he (2^s)
  have hg : 2*(δ/4)^(2^s) ≤ (δ/2)^(2^s) := by
    rw [show δ/2 = 2*(δ/4) by ring,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_self_pow₀ (by norm_num) (by positivity)
  linarith only [hg,hu,hl,(hb.cube _ hF).trans ht]

#print axioms residual_mean
#print axioms high

end Cyclic.Orders.Nil.Regular
end
