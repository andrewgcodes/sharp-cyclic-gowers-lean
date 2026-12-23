import OrdersCoordNearFourTransport

/-! The two nonzero tent weights. At a wrap of the clock, one pair
of terms changes places and both unmatched terms have small weight. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Gowers
open Control.Period (phase_norm)
set_option autoImplicit false
variable {r s p : ℕ} {d U V : ℝ}

lemma scalar_gap {x y : ℝ} {k : ℤ} (h : |y-x-k| ≤ U) :
    ‖e x-e y‖ ≤ 8*U := by
  rw [norm_sub_rev,← e_int x k]
  apply (phase_lip _ _).trans
  rw [← sub_sub]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

private lemma weighted {a b x y : ℝ} (h : |a-b| ≤ d) (hb : |b| ≤ 1)
    (he : ‖e x-e y‖ ≤ V) :
    ‖(a:ℂ)*e x - (b:ℂ)*e y‖ ≤ d + V := by
  rw [show (a:ℂ)*e x - (b:ℂ)*e y = (↑(a-b):ℂ) * e x + b * (e x - e y) by
    rw [Complex.ofReal_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    phase_norm,mul_one]
  exact add_le_add h ((mul_le_of_le_one_left (norm_nonneg _) hb).trans he)

private lemma unmatched {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ d)
    (x y : ℝ) : ‖(a:ℂ)*e x - (b:ℂ)*e y‖ ≤ d := by
  refine (norm_sub_le _ _).trans ?_
  rwa [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    phase_norm,phase_norm,mul_one,mul_one,abs_of_nonneg ha,abs_of_nonneg hb]

lemma tent_compare {α β : ℝ} {t u : ℝ} {m : ℤ} (ht : t ∈ Set.Ico (0:ℝ) 1)
    (hu : u ∈ Set.Ico (0:ℝ) 1) (hd : d < 1) (hv : 0 ≤ V)
    (hc : |u+m-t| ≤ d)
    (h₀ : ‖e (α*t) - e (β*(u+m))‖ ≤ V)
    (h₁ : ‖e (α*(t-1)) - e (β*(u+m-1))‖ ≤ V) :
    ‖((↑(1-t):ℂ)*e (α*t)+t*e (α*(t-1))) -
     ((↑(1-u):ℂ)*e (β*u)+u*e (β*(u-1)))‖ ≤ 2*(d+V) := by
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hu,hu'⟩ := hu
  rw [abs_le] at hc
  have hmu : (m:ℝ) < 2 := by linarith
  have hml : (-2:ℝ) < m := by linarith
  have hmu' : m < 2 := by exact_mod_cast hmu
  have hml' : (-2:ℤ) < m := by exact_mod_cast hml
  have hua : |1-u| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have hub : |u| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl|rfl|rfl
  · norm_num [← sub_eq_add_neg] at hc h₀
    rw [add_comm ((↑(1-u):ℂ)*_),add_sub_add_comm]
    apply (norm_add_le _ _).trans
    have h := weighted (d := d) (a := 1-t) (abs_le.mpr (by constructor <;> linarith)) hub h₀
    have h' := unmatched ht (sub_nonneg.mpr hu'.le) (by linarith : t + (1-u) ≤ d)
      (α*(t-1)) (β*u)
    exact (add_le_add h h').trans (by linarith)
  · simp only [Int.cast_zero,add_zero] at hc h₀ h₁
    rw [add_sub_add_comm,two_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add (weighted (abs_le.mpr (by constructor <;> linarith)) hua h₀)
      (weighted (abs_le.mpr (by constructor <;> linarith)) hub h₁)
  · simp only [Int.cast_one,add_sub_cancel_right] at hc h₁
    rw [add_comm ((↑(1-u):ℂ)*_),add_sub_add_comm]
    apply (norm_add_le _ _).trans
    have h := weighted (d := d) (a := t) (abs_le.mpr (by constructor <;> linarith)) hua h₁
    have h' := unmatched (sub_nonneg.mpr ht'.le) hu (by linarith : 1-t+u ≤ d)
      (α*t) (β*(u-1))
    exact (add_le_add h' h).trans (by linarith)


variable {G : Gate r s} {a b b' : Point r s} {v : Vec r}

lemma matched_unique (hb : G.Admits v b) (hb' : G.Admits v b')
    (h : ‖b-a‖ ≤ d) (h' : ‖b'-a‖ ≤ d) (hd : 2*d < 1) : b = b' := by
  apply G.sep hb hb'
  rw [show b-b' = (b-a)-(b'-a) by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith)

lemma Transport.eval [NeZero p] {t t' : ZMod p} (h : G.Transport t v t' a d)
    (hb : G.Admits v b) (hd : 2*d < 1) (hba : ‖b-a‖ ≤ d)
    {R : ℝ} (hR : 1 ≤ R) (ha' : ‖a‖ ≤ R) (hb' : ‖b‖ ≤ R) :
    ‖phi (G.α a.1 a.2) t - phi (G.α b.1 b.2) t'‖ ≤ 50*cost r s R*d := by
  let T := (t.val:ℝ)/p
  let T' := (t'.val:ℝ)/p
  have ht : T ∈ Set.Ico (0:ℝ) 1 := grid_scale t
  have hu : T' ∈ Set.Ico (0:ℝ) 1 := grid_scale t'
  have hd' := (norm_nonneg _).trans hba
  have hc := one_le_cost r s hR
  have hall (n : ℤ) (hn : |T+n| ≤ 1) :
      ∃ m : ℤ, |T'+m-(T+n)| ≤ d ∧
        ‖e (G.α a.1 a.2*(T+n)) - e (G.α b.1 b.2*(T'+m))‖ ≤ 8*(3*cost r s R*d) := by
    obtain ⟨b',m,he,hle,htm,k,hk⟩ := h n hn
    have heq := matched_unique he hb hle hba hd
    subst b'
    refine ⟨m,htm,?_⟩
    rw [mul_comm (G.α _ _),mul_comm (G.α _ _)]
    exact scalar_gap (G.restore hR ha' hb' hba hn htm hk)
  obtain ⟨m,hm,h₀⟩ := hall 0 (by simp only [Int.cast_zero,add_zero,abs_of_nonneg ht.1]; exact ht.2.le)
  obtain ⟨n,hn,h₁⟩ := hall (-1) (by
    have := ht.1
    have := ht.2
    rw [Int.cast_neg,Int.cast_one,abs_le]
    constructor <;> linarith)
  simp only [Int.cast_zero,add_zero] at hm h₀
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg] at hn h₁
  have hmn : (n:ℝ) = m-1 := by
    have hi : Coord.Resolution.IsZ ((n:ℝ)-((m:ℝ)-1)) := ⟨n-(m-1),by push_cast; rfl⟩
    apply sub_eq_zero.mp
    apply integer_gap hi
    rw [abs_le] at hm hn
    rw [abs_lt]; constructor <;> linarith
  rw [hmn,← add_sub_assoc] at h₁
  have hpos : 0 ≤ 8*(3*cost r s R*d) := by have := zero_le_one.trans hc; positivity
  exact (tent_compare ht hu (by linarith) hpos hm h₀ h₁).trans (by nlinarith)

#print axioms tent_compare
#print axioms Transport.eval
end Cyclic.Orders.NearFour.Gate
