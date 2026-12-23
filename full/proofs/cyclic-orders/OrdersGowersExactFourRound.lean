import OrdersGowersExactFourGoal
import OrdersPeel

/-! Rounding a first-slot linear functional incurs an error depending
only on its number of coordinates. No bound on the functional is used. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m p r j L : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}

lemma turn_of_cast {d : ℤ} {a : ZMod p} (hd : (d:ZMod p) = a) :
    ∃ z : ℤ, (d:ℝ)/p - (a.val:ℝ)/p = z := by
  have hh : ((d - a.val : ℤ) : ZMod p) = 0 := by simp [hd]
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh
  have he : (d:ℝ) - a.val = p * (z:ℝ) := by exact_mod_cast hz
  exact ⟨z,by rw [← sub_div,he,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]⟩

lemma turn_sum {y : ZMod p} {l : Vec m} (hl : Congruent γ y l) (c : Fin m → ℤ) :
    ∃ z : ℤ, (((∑ i, c i • γ i).val:ℝ)*y.val/p) - ∑ i, (c i:ℝ)*l i = z := by
  let a := ∑ i, c i • γ i
  obtain ⟨z,hz⟩ := turn_of_cast (d := (a.val:ℤ)*y.val) (a := a*y) (by simp)
  obtain ⟨u,hu⟩ := turn_of_cast (d := ∑ i, c i * ((γ i*y).val:ℤ)) (a := a*y)
    (by simp [a,sum_mul,zsmul_eq_mul,mul_assoc])
  choose b hb using hl
  refine ⟨z-u-∑ i, c i * b i,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hz
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_div,mul_div_assoc] at hu
  change (a.val:ℝ)*y.val/p - _ = _
  simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,← hb,mul_sub,sum_sub_distrib]
  linarith

lemma turn_add (a b y : ZMod p) :
    ∃ z : ℤ, ((a+b).val:ℝ)*y.val/p - (a.val:ℝ)*y.val/p - (b.val:ℝ)*y.val/p = z := by
  obtain ⟨z,hz⟩ := turn_of_cast (d := (a.val:ℤ)+b.val) (a := a+b) (by simp)
  simp only [Int.cast_add,Int.cast_natCast] at hz
  refine ⟨-z*(y.val:ℤ),?_⟩
  rw [Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  linear_combination -(y.val:ℝ) * hz

omit [NeZero p] in
lemma sum_bound {ι : Type} [Fintype ι] (f : ι → ℝ) {R : ℝ}
    (h : ∀ i, |f i| ≤ R) : |∑ i, f i| ≤ Fintype.card ι * R := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

omit [NeZero p] in
lemma dot_bound {c : Fin m → ℤ} (hc : ∀ i, (c i).natAbs ≤ 2^L) (l : Vec m) :
    |∑ i, (c i:ℝ)*l i| ≤ m * ((2:ℝ)^L * ‖l‖) := by
  conv_rhs => lhs; rw [← Fintype.card_fin m]
  apply sum_bound
  intro i
  rw [abs_mul,← Real.norm_eq_abs (l i)]
  exact mul_le_mul (by exact_mod_cast (show |c i| ≤ (2:ℤ)^L by
    simpa using (Int.ofNat_le.mpr (hc i)))) (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)

def index (γ : Fin m → ZMod p) (V : Form m) :=
  ∑ i, round (V (Pi.single i 1)) • γ i

lemma rounded (V : Form m) (hm : m ≤ 2^j) :
    Tracks γ χ (2^j) V (index γ V) := by
  intro y l v hl _
  obtain ⟨z,hz⟩ := turn_sum hl (fun i => round (V (Pi.single i 1)))
  have he : V l = ∑ i, V (Pi.single i 1) * l i := by
    have hs : l = ∑ i, Pi.single i (l i) := by
      ext a
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hs]
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [show (Pi.single i (l i) : Vec m) = l i • Pi.single i 1 by
      ext a
      by_cases h : a = i <;> simp [h],map_smul,smul_eq_mul,mul_comm]
  refine ⟨z,?_⟩
  unfold index
  rw [he,← hz,sub_sub_sub_cancel_left,← sum_sub_distrib]
  have h : |∑ i, ((round (V (Pi.single i 1)):ℝ) * l i - V (Pi.single i 1)* l i)| ≤
      (Fintype.card (Fin m):ℝ) * max ‖l‖ ‖v‖ := by
    apply sum_bound
    intro i
    rw [← sub_mul,abs_mul,abs_sub_comm]
    apply (mul_le_of_le_one_left (abs_nonneg _)
      ((abs_sub_round _).trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
    ((norm_nonneg l).trans (le_max_left _ _)))

#print axioms rounded
end Cyclic.Orders.NearFour.Exact.Test
end
