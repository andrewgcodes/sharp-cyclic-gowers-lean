import OrdersPromoteFlagOne

/-! Tensor the scalar Fourier expansions before identifying coincident
frequencies. Discarding any tuple with one large coordinate costs at
most the sum of the individual tails. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open Finset NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m n : ℕ} [NeZero p]

def freq (U : Fin m → ZMod p) (a : X p m) := ∑ i, a i * U i
def coeff (w : Fin m → ZMod p → ℂ) (a : X p m) := ∏ i, w i (a i)
def inside (n : ℕ) (a : X p m) := ∀ i, ¬large n (a i)

lemma inside_box (U : Fin m → ZMod p) {a : X p m} (ha : inside n a) :
    InBox U (100*n) (-freq U a) := by
  refine ⟨fun i => -label (a i),fun i => ?_,?_⟩
  · rw [Int.natAbs_neg]
    exact le_of_not_gt (ha i)
  simp only [neg_smul,zsmul_eq_mul,label_cast,sum_neg_distrib,freq]

lemma freq_chi (U : Fin m → ZMod p) (a : X p m) (x : ZMod p) :
    chi (freq U a) x = ∏ i, chi (a i) (U i*x) := by
  suffices ∀ s : Finset (Fin m), chi (∑ i ∈ s, a i*U i) x =
      ∏ i ∈ s, chi (a i) (U i*x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,Cluster.chi_plus,ih]
    simp only [chi,mul_assoc]

lemma coeff_sum (w : Fin m → ZMod p → ℂ)
    (h : ∀ i, (∑ k, ‖w i k‖) ≤ 16) :
    (∑ a, ‖coeff w a‖) ≤ 16^m := by
  simp only [coeff,norm_prod]
  rw [← Fintype.prod_sum (fun i k => ‖w i k‖)]
  exact (prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
    (fun i _ => h i)).trans_eq (by simp)

lemma coord_tail (w : Fin m → ZMod p → ℂ)
    (h : ∀ i, (∑ k, ‖w i k‖) ≤ 16)
    (ht : ∀ i, (∑ k, if large n k then ‖w i k‖ else 0) ≤ 16*eps (50*n))
    (j : Fin m) :
    (∑ a : X p m, if large n (a j) then ‖coeff w a‖ else 0) ≤
      (16*eps (50*n))*16^m := by
  let z := fun i k => if i=j then (if large n k then ‖w i k‖ else 0) else ‖w i k‖
  have hn (i k) : 0 ≤ z i k := by unfold z; split_ifs <;> positivity
  have he (a : X p m) :
      (if large n (a j) then ‖coeff w a‖ else 0) = ∏ i, z i (a i) := by
    by_cases hj : large n (a j)
    · rw [if_pos hj,coeff,norm_prod]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i = j <;> simp [z,hi,hj]
    rw [if_neg hj]
    exact (prod_eq_zero (mem_univ j) (by simp [z,hj])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum z,← mul_prod_erase _ _ (mem_univ j)]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _)
    (by unfold eps; positivity)
  · simpa only [z,if_true] using ht j
  have hs (i) (hi : i ∈ univ.erase j) : ∑ k, z i k ≤ 16 := by
    simpa only [z,if_neg (mem_erase.mp hi).1] using h i
  apply (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => hn _ _) hs).trans
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) (by simp [card_erase_of_mem])

lemma coeff_tail (w : Fin m → ZMod p → ℂ)
    (h : ∀ i, (∑ k, ‖w i k‖) ≤ 16)
    (ht : ∀ i, (∑ k, if large n k then ‖w i k‖ else 0) ≤ 16*eps (50*n)) :
    (∑ a, if inside n a then 0 else ‖coeff w a‖) ≤ m*(16*eps (50*n)*16^m) := by
  have hp (a : X p m) (i : Fin m) :
      0 ≤ if large n (a i) then ‖coeff w a‖ else 0 := by split <;> positivity
  have hh (a : X p m) : (if inside n a then 0 else ‖coeff w a‖) ≤
      ∑ i, if large n (a i) then ‖coeff w a‖ else 0 := by
    split
    · exact sum_nonneg (fun _ _ => hp _ _)
    next hb =>
      unfold inside at hb
      push Not at hb
      obtain ⟨i,hi⟩ := hb
      have he := single_le_sum (s := univ) (fun j _ => hp a j) (mem_univ i)
      rwa [if_pos hi] at he
  apply (sum_le_sum (s := univ) fun a _ => hh a).trans
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => coord_tail w h ht i)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

def factor (U : Fin m → ZMod p) (lam : NearFour.Vec m) (x : ZMod p) :=
  e (-(∑ j, (lam j - (round (lam j):ℝ))*center (U j*x)))

theorem series (n : ℕ) (U : Fin m → ZMod p) (c lam : NearFour.Vec m) :
    ∃ W : X p m → ℂ, (∑ a, ‖W a‖) ≤ 16^m ∧
      (∑ a, if inside n a then 0 else ‖W a‖) ≤ m*(16*eps (50*n)*16^m) ∧
      ∀ x, (∀ i, |center (U i*x)-c i| ≤ 1/16) →
      (∑ a, W a * chi (freq U a) x) = factor U lam x := by
  let L := fun i => -(lam i - (round (lam i):ℝ))
  have hL (i) : |L i| ≤ 1 := by
    rw [show L i = _ from rfl,abs_neg]
    exact (abs_sub_round _).trans (by norm_num)
  choose w hw ht he using fun i => scalar p n (c i) (hL i)
  refine ⟨coeff w,coeff_sum w hw,coeff_tail w hw ht,?_⟩
  intro x hx
  have h₁ : ∏ i, e (L i * center (U i*x)) = factor U lam x := by
    simp only [factor,L,neg_mul,← sum_neg_distrib,e,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
  simp only [coeff,freq_chi,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => w i a * chi a (U i*x))]
  exact (prod_congr rfl fun i _ => he i _ (hx i)).trans h₁

#print axioms series
end Cyclic.Orders.Flag.Fraction
end
