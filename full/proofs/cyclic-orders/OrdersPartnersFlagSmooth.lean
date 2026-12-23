import OrdersPartnersFlagOrth

noncomputable section
namespace Cyclic.Orders.Flag.Digits
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (Z Grid eps)
open NearFour (Regular defect)
open scoped Pointwise
variable {p m M B n : ℕ} {ι : Type} [Fintype ι]

variable [NeZero p]

def smooth (w : ZMod p → ℝ) (f : ZMod p → ℂ) (h : ZMod p) : ℂ :=
  𝔼 t, (w t:ℂ) * autocorr f (h+t)

def multiplier (w : ZMod p → ℝ) (ξ : ZMod p) := 𝔼 t, (w t:ℂ) * chi ξ t

lemma smooth_hat (w : ZMod p → ℝ) (f : ZMod p → ℂ) (ξ : ZMod p) :
    hat (smooth w f) ξ = multiplier w ξ * (‖hat f ξ‖^2:ℝ) := by
  rw [← hat_autocorr,hat,multiplier,expect_mul]
  unfold smooth
  simp only [expect_mul]
  rw [expect_comm]
  apply expect_congr rfl
  intro t _
  rw [hat,mul_expect]
  apply Fintype.expect_equiv (Equiv.addRight t)
  intro h
  have hχ : chi ξ t * conj (chi ξ t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi,one_pow,Complex.ofReal_one]
  simp only [Equiv.coe_addRight,chi_add,map_mul]
  linear_combination -(w t:ℂ) * autocorr f (h+t) * conj (chi ξ h) * hχ

lemma smooth_le {w : ZMod p → ℝ} {Q : Finset (ZMod p)} (hw : ∀ x, 0 ≤ w x)
    (hm : (𝔼 t, w t) = 1) (hq : ∀ ξ, multiplier w ξ ≠ 0 → ξ ∈ Q)
    (f : ZMod p → ℂ) :
    (𝔼 h, ‖smooth w f h‖^2) ≤ ∑ ξ ∈ Q, ‖hat f ξ‖^4 := by
  have hb (ξ) : ‖multiplier w ξ‖ ≤ 1 := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (le_trans ?_ hm.le)
    apply expect_le_expect
    intro t _
    rw [norm_mul,norm_chi,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _)]
  rw [← parseval,← sum_subset (subset_univ Q) (f := fun ξ => ‖hat (smooth w f) ξ‖^2) ?_]
  · apply sum_le_sum
    intro ξ _
    rw [smooth_hat,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (sq_nonneg _) (hb ξ)) _
  · intro ξ _ hn
    rw [smooth_hat,not_ne_iff.mp (mt (hq ξ) hn),zero_mul,norm_zero]
    norm_num

def shifts (u : ZMod p → Z m) (D : Finset (Z m)) (B : ℕ) (h : ZMod p) :=
  let F := Cube.values (defect u)
  (({u h}+D-F-F).filter fun z => ∀ j, (z j).natAbs ≤ 2*B)

lemma shift_bound (u : ZMod p → Z m) (D : Finset (Z m)) (B : ℕ) (h : ZMod p) :
    ∀ v ∈ shifts u D B h, ∀ j, (v j).natAbs ≤ 2*B :=
  fun _ hv => (mem_filter.mp hv).2

lemma shift_card {u : ZMod p → Z m} {D : Finset (Z m)}
    (hu : Regular n u) (hD : D.card ≤ 2^n) (B : ℕ) (h : ZMod p) :
    (shifts u D B h).card ≤ 2^(3*n) := by
  refine (card_filter_le _ _).trans (card_sub_le.trans ((Nat.mul_le_mul
    (card_sub_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul
      (card_singleton _).le hD)) hu)) hu).trans_eq ?_))
  rw [one_mul,← pow_add,← pow_add,show n+n+n = 3*n by omega]

lemma mem_shift {u : ZMod p → Z m} {D : Finset (Z m)}
    {t : ZMod p} (ht : u t ∈ D) (x h : ZMod p)
    (hb : ∀ j, ((u (x+(h+t)) - u x) j).natAbs ≤ 2*B) :
    u (x+(h+t)) - u x ∈ shifts u D B h := by
  refine mem_filter.mpr ⟨?_,hb⟩
  have he : u (x+(h+t)) - u x =
      u h + u t - defect u (h,t) - defect u (x,h+t) := by
    simp only [defect]
    abel
  rw [he]
  exact sub_mem_sub (sub_mem_sub (add_mem_add (mem_singleton_self _) ht)
    (Cube.value_mem _ _)) (Cube.value_mem _ _)

#print axioms smooth_le
#print axioms mem_shift

end Cyclic.Orders.Flag.Digits
end
