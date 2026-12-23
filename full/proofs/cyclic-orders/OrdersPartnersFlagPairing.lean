import OrdersPartnersFlagSmooth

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

variable [NeZero p] [NeZero M] {u : ZMod p → Z m} {D : Finset (Z m)}
    {v : ZMod p → ι → Z m} {a : ZMod p → ι → ℝ} {w : ZMod p → ℝ}

def hit (a : ZMod p → ι → ℝ) (v : ZMod p → ι → Z m) (u : ZMod p → Z m) (x : ZMod p) :=
  ∑ i with v x i = u x, a x i

def transform (a : ZMod p → ι → ℝ) (v : ZMod p → ι → Z m) (ℓ : Z m →+ ℝ) (θ : Grid M m)
    (x : ZMod p) := signal (v x) (a x) ℓ θ

lemma keep (hv : ∀ x i j, (v x i j).natAbs ≤ B) (ha : ∀ x i, 0 ≤ a x i)
    (D : Finset (Z m)) (u : ZMod p → Z m) (h t x : ZMod p) :
    (if u t ∈ D then (1:ℝ) else 0) * (hit a v u x * hit a v u (x+(h+t))) ≤
      ∑ i, ∑ j, if v (x+(h+t)) j - v x i ∈ shifts u D B h then
        a x i * a (x+(h+t)) j else 0 := by
  rw [hit,hit,sum_filter,sum_filter,sum_mul,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases ht : u t ∈ D
  · by_cases hi : v x i = u x
    · by_cases hj : v (x+(h+t)) j = u (x+(h+t))
      · have hd : v (x+(h+t)) j - v x i ∈ shifts u D B h := by
          rw [hj,hi]
          apply mem_shift ht
          intro k
          rw [← hj,← hi]
          exact (Int.natAbs_sub_le _ _).trans
            ((Nat.add_le_add (hv _ _ _) (hv _ _ _)).trans_eq (two_mul _).symm)
        rw [if_pos ht,if_pos hi,if_pos hj,if_pos hd,one_mul]
      rw [if_neg hj,mul_zero,mul_zero]
      split <;> first | exact le_rfl | exact mul_nonneg (ha _ _) (ha _ _)
    rw [if_neg hi,zero_mul,mul_zero]
    split <;> first | exact le_rfl | exact mul_nonneg (ha _ _) (ha _ _)
  rw [if_neg ht,zero_mul]
  split <;> first | exact le_rfl | exact mul_nonneg (ha _ _) (ha _ _)

def count (w : ZMod p → ℝ) (D : Finset (Z m)) (u : ZMod p → Z m) (f : ZMod p → ℝ)
    (h : ZMod p) :=
  𝔼 t, (if u t ∈ D then w t else 0) * 𝔼 x, f x * f (x+(h+t))

lemma pair_bound (hv : ∀ x i j, (v x i j).natAbs ≤ B) (ha : ∀ x i, 0 ≤ a x i)
    (hw : ∀ t, 0 ≤ w t) (hM : 4*B < M) (D : Finset (Z m)) (u : ZMod p → Z m)
    (ℓ : Z m →+ ℝ) (h : ZMod p) :
    count w D u (hit a v u) h ≤
      (𝔼 θ : Grid M m, smooth w (transform a v ℓ θ) h *
        conj (probe ℓ (shifts u D B h) θ)).re := by
  simp only [smooth,autocorr,expect_mul,mul_expect]
  rw [expect_comm,Complex.re_expect]
  apply expect_le_expect
  intro t _
  rw [expect_comm,Complex.re_expect,mul_expect]
  apply expect_le_expect
  intro x _
  have he (θ : Grid M m) :
      (w t:ℂ) * (conj (transform a v ℓ θ x) * transform a v ℓ θ (x+(h+t))) *
          conj (probe ℓ (shifts u D B h) θ) =
        (w t:ℂ) * (conj (signal (v x) (a x) ℓ θ) *
          signal (v (x+(h+t))) (a (x+(h+t))) ℓ θ * conj (probe ℓ (shifts u D B h) θ)) :=
    mul_assoc _ _ _
  simp_rw [he]
  rw [← mul_expect,Complex.re_ofReal_mul,hit_pair ℓ hM (shift_bound u D B h)
    (hv _) (hv _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (keep hv ha D u h t x) (hw t))
  split <;> simp

lemma count_mean (w : ZMod p → ℝ) (D : Finset (Z m)) (u : ZMod p → Z m)
    (f : ZMod p → ℝ) :
    (𝔼 h, count w D u f h) =
      (𝔼 t, if u t ∈ D then w t else 0) * (𝔼 x, f x)^2 := by
  unfold count
  rw [expect_comm,expect_mul]
  apply expect_congr rfl
  intro t _
  rw [← mul_expect,expect_comm,sq,expect_mul]
  apply congrArg ((if u t ∈ D then w t else 0) * ·)
  apply expect_congr rfl
  intro x _
  rw [← mul_expect]
  have ht : (𝔼 h, f (x+(h+t))) = 𝔼 x, f x :=
    Fintype.expect_equiv ((Equiv.addRight t).trans (Equiv.addLeft x)) _ _ (fun _ => rfl)
  rw [ht]

#print axioms pair_bound
#print axioms count_mean

end Cyclic.Orders.Flag.Digits
end
