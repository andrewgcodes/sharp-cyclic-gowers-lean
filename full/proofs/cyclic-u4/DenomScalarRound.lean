import DenomScalarTests

/-! A bounded integer rounding with explicit lifts. Alternating sums
of rounded values on good cubes lie in a set of absolute size. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


def code (φ : Character V) (Q : ℕ) (x : V) : ℤ :=
  round (Q * φ x) - (Q:ℤ)*round (φ x)

def Track (φ : Character V) (Q : ℕ) (x : V) (y : ℤ) (t : ℝ) :=
  ∃ z : ℤ, |(Q:ℝ)*φ x - ((y:ℝ)+Q*z)| ≤ t

variable {φ : Character V} {Q : ℕ} {v w : V} {y z : ℤ} {s t : ℝ}

theorem track_code (φ : Character V) (Q : ℕ) (v : V) : Track φ Q v (code φ Q v) 1 := by
  refine ⟨round (φ v),?_⟩
  rw [code,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_add_cancel]
  exact (abs_sub_round _).trans (by norm_num)

theorem code_bound (φ : Character V) (hq : 0 < Q) (v : V) :
    |(code φ Q v : ℝ)| ≤ 2*Q := by
  have h₁ := abs_sub_round (Q*φ v)
  have h₂ := mul_le_mul_of_nonneg_left (abs_sub_round (φ v)) (Nat.cast_nonneg Q)
  have h₃ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  rw [code,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  have h₄ := abs_sub_le ((round (Q*φ v)):ℝ) ((Q:ℝ)*φ v) ((Q:ℝ)*↑(round (φ v)))
  rw [abs_sub_comm (↑(round (Q*φ v)):ℝ) ((Q:ℝ)*φ v),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)] at h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem Track.sub (hv : Track φ Q v y s) (hw : Track φ Q w z t) :
    Track φ Q (v-w) (y-z) (s+t) := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hw
  refine ⟨i-j,?_⟩
  rw [map_sub,Int.cast_sub,Int.cast_sub]
  convert (abs_sub _ _).trans (add_le_add hi hj) using 2
  all_goals first | rfl | ring

theorem Track.mono (hv : Track φ Q v y s) (h : s ≤ t) : Track φ Q v y t := by
  obtain ⟨k,hk⟩ := hv
  exact ⟨k,hk.trans h⟩

theorem Track.mul (hv : Track φ Q v y s) (c : ℤ) :
    Track φ Q (c • v) (c*y) (|(c:ℝ)| * s) := by
  obtain ⟨i,hi⟩ := hv
  refine ⟨c*i,?_⟩
  rw [map_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_mul]
  have hh := mul_le_mul_of_nonneg_left hi (abs_nonneg (c:ℝ))
  rw [← abs_mul] at hh
  convert hh using 2
  all_goals first | rfl | ring

theorem Track.sum {x : ι → V} {y : ι → ℤ} (h : ∀ i, Track φ Q (x i) (y i) t) :
    Track φ Q (∑ i, x i) (∑ i, y i) (Fintype.card ι*t) := by
  unfold Track at *
  choose w hw using h
  refine ⟨∑ i, w i,?_⟩
  rw [map_sum,Int.cast_sum,Int.cast_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ => hw i)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem Track.ev {P : Fin d → V} {F : Fin d → ℤ} {c : Fin d → ℤ}
    (h : ∀ j, Track φ Q (P j) (F j) t) (ht : 0 ≤ t) (hc : ∀ j, (c j).natAbs ≤ 2^b) :
    Track φ Q (Exact.ev P c) (∑ j, c j * F j) (d*(2^b*t)) := by
  have hw (j) : Track φ Q (c j • P j) (c j * F j) (2^b*t) := by
    apply ((h j).mul (c j)).mono
    apply mul_le_mul_of_nonneg_right _ ht
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hc j
  have hsum := Track.sum hw
  rw [Fintype.card_fin] at hsum
  exact hsum

theorem Track.alternation {x : Idx → V} {y : Idx → ℤ} (h : ∀ i, Track φ Q (x i) (y i) t) :
    Track φ Q (alt x) (alt y) (8*t) := by
  have hh (i j k l : Idx) := ((h i).sub (h j)).sub ((h k).sub (h l))
  rw [show 8*t = (t+t+(t+t))+(t+t+(t+t)) by ring]
  exact (hh _ _ _ _).sub (hh _ _ _ _)

theorem alt_bound (x : Idx → ℤ) (h : ∀ i, |(x i:ℝ)| ≤ t) :
    |((alt x:ℤ):ℝ)| ≤ 8*t := by
  have hh {u v : ℤ} {m : ℝ} (hu : |(u:ℝ)| ≤ m) (hv : |(v:ℝ)| ≤ m) :
      |((u-v:ℤ):ℝ)| ≤ m+m := by
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add hu hv)
  have hs (i j k l : Idx) := hh (hh (h i) (h j)) (hh (h k) (h l))
  rw [show 8*t = (t+t+(t+t))+(t+t+(t+t)) by ring]
  exact hh (hs _ _ _ _) (hs _ _ _ _)

#print axioms Track.ev
#print axioms Track.alternation

theorem Track.zero_of_small (x : V) (ht : |φ x - round (φ x)| ≤ t) :
    Track φ Q x 0 (Q*t) := by
  refine ⟨round (φ x),?_⟩
  rw [Int.cast_zero, zero_add, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

theorem error_small {m : ℕ} {P : Fin d → V}
    (hd : d ≤ m) (hn : n ≤ m)
    (h : ∀ i, |φ (P i)-round (φ (P i))| ≤ 1/threshold m)
    (hv : IBox n P v) : Track φ (period m) v 0 1 := by
  obtain ⟨z,hz,rfl⟩ := hv
  have he := Track.ev (F := fun _ => 0) (Q := period m)
    (fun i => Track.zero_of_small _ (h i)) (by have := threshold_pos m; positivity) hz
  simp only [mul_zero,sum_const_zero] at he
  apply he.mono
  have hm : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  have hm' : (2:ℝ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) hn
  rw [period,threshold,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← mul_assoc,
    mul_one_div,div_le_one (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hm hm' (by positivity) (by positivity))
    (by positivity)).trans_eq
  rw [← pow_add,← pow_add]
  congr 1
  omega

theorem carry_bound (hq : 0 < Q) (hv : Track φ Q v 0 1)
    (hy : Track φ Q v y 8) (hb : |(y:ℝ)| ≤ 16*Q) :
    ∃ i j : ℤ, |i| ≤ 9 ∧ |j| ≤ 25 ∧ y = i+Q*j := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb'⟩ := hy
  let j := a-b
  let i := y-Q*j
  have hi : |(i:ℝ)| ≤ 9 := by
    rw [show i = y-Q*(a-b) by rfl,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sub]
    rw [Int.cast_zero] at ha
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hb').1,(abs_le.mp hb').2]
  have hj : |(j:ℝ)| ≤ 25 := by
    have he : (Q:ℝ)*j = y-(i:ℝ) := by
      unfold i
      push_cast
      ring
    have h := abs_sub (y:ℝ) (i:ℝ)
    rw [← he,abs_mul,abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)] at h
    have hQ : (1:ℝ) ≤ Q := by exact_mod_cast hq
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Q from Nat.cast_pos.mpr hq)
    linarith only [h,hb,hi,hQ]
  exact ⟨i,j,by exact_mod_cast hi,by exact_mod_cast hj,by unfold i; abel⟩

def carries (Q : ℕ) : Finset ℤ :=
  ((Icc (-9:ℤ) 9) ×ˢ (Icc (-25:ℤ) 25)).image (fun p => p.1+Q*p.2)

theorem carries_len (Q : ℕ) : len (carries Q) ≤ 2^10 := by
  apply (len_image _ _).trans
  norm_num [len,card_product,Int.card_Icc, Int.toNat]

theorem carry_mem (x : Idx → V) (hq : 0 < Q) (hv : Track φ Q (alt x) 0 1) :
    alt (fun i => code φ Q (x i)) ∈ carries Q := by
  have hy := Track.alternation (fun i => track_code φ Q (x i))
  have hb := alt_bound (fun i => code φ Q (x i)) (fun i => code_bound φ hq (x i))
  rw [show (8:ℝ)*(2*Q) = 16*Q by ring] at hb
  rw [mul_one] at hy
  obtain ⟨i,j,hi,hj,he⟩ := carry_bound hq hv hy hb
  exact mem_image.mpr ⟨(i,j),mem_product.mpr
    ⟨mem_Icc.mpr (abs_le.mp hi), mem_Icc.mpr (abs_le.mp hj)⟩,he.symm⟩

#print axioms error_small
#print axioms carry_mem
end Cyclic.Denom.Scalar
end
