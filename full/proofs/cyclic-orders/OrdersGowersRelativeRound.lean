import OrdersGowersRelativeDefs
import OrdersGowersExactFourRound

/-! Frequency units are used throughout. The character of a rounded
coefficient depends on its residue, while the real linear functional
uses the full integer. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset
open NearFour (Vec BiAffine)
open NearFour.Exact (Congruent)
open scoped BigOperators
set_option autoImplicit false
variable {p m d n : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {i : Fin m}
  {U : Vec d} {P : BiAffine m m} {Q : Fin d → BiAffine m m}
  {x y : Vec m} {ν : ZMod p}

theorem integer_coeff {c : Fin d → ℤ} (hi : γ i = 1)
    {t : ZMod p} {l : Vec m} {w : Vec d} (hl : Congruent γ t l)
    (hw : Congruent (frequencies p c) t w) (j : Fin d) :
    ∃ k : ℤ, (c j:ℝ) * l i - w j = k := by
  obtain ⟨a,ha⟩ := hl i
  rw [hi,one_mul] at ha
  obtain ⟨b,hb⟩ := hw j
  obtain ⟨z,hz⟩ := NearFour.Exact.Test.turn_of_cast
    (d := c j * (t.val:ℤ)) (a := frequencies p c j * t) (by simp [frequencies])
  rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc] at hz
  exact ⟨c j*a+z-b,by rw [Int.cast_sub,Int.cast_add,Int.cast_mul,← ha,← hz,← hb]; ring⟩

omit [NeZero p] in
private theorem error_bound (hd : d ≤ 2^n) (U : Vec d) (i : Fin m)
    (l : Vec m) (w E : Vec d) (hE : ∀ j, |E j| ≤ (2:ℝ)^n) :
    |∑ j, ((U j - (rounded U j:ℝ))*l i + w j)*E j| ≤
      2^(2*n+1) * max ‖l‖ ‖w‖ := by
  let R := max ‖l‖ ‖w‖
  have hR : 0 ≤ R := (norm_nonneg l).trans (le_max_left ..)
  have h₁ : |l i| ≤ R := (norm_le_pi_norm l i).trans (le_max_left ..)
  have h₂ (j) : |w j| ≤ R := (norm_le_pi_norm w j).trans (le_max_right ..)
  have h (j) : |((U j - (rounded U j:ℝ))*l i + w j)*E j| ≤ (R+R)*2^n := by
    rw [abs_mul]
    apply mul_le_mul _ (hE j) (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans
      (by norm_num : (1:ℝ)/2 ≤ 1))).trans h₁) (h₂ j)
  apply (NearFour.Exact.Test.sum_bound _ h).trans
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ 2^n by exact_mod_cast hd)
    (by positivity : 0 ≤ (R+R)*(2:ℝ)^n)).trans_eq ?_
  rw [two_mul n,pow_succ,pow_add]
  unfold R
  ring

theorem Represents.tracks (h : Represents n U P Q x y ν) (hd : d ≤ 2^n) (hi : γ i = 1) :
    Tracks γ (frequencies p (rounded U)) (2^(2*n+1)) (form i (rounded U) P Q x y) ν := by
  intro t l w hl hw
  obtain ⟨E,hE,hQ,b,hν⟩ := h
  choose u hu using integer_coeff hi hl hw
  choose v hv using hQ
  obtain ⟨a,ha⟩ := hl i
  rw [hi,one_mul] at ha
  have hclock : l i * p = (((t.val:ℤ)+a*p:ℤ):ℝ) := by
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← ha]
    have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    field_simp
    ring
  have hsum : l i * (∑ j, U j * E j) -
      (∑ j, ((rounded U j:ℝ) * l i - w j) * (Q j).eval x y) -
      ((∑ j, u j * v j : ℤ):ℝ) =
      ∑ j, ((U j - (rounded U j:ℝ))*l i + w j)*E j := by
    rw [Int.cast_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,← hu,← hv]
    ring
  refine ⟨(∑ j, u j*v j) + b*((t.val:ℤ)+a*p) - (ν.val:ℤ)*a,?_⟩
  rw [form_apply,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,← hclock]
  apply le_trans _ (error_bound hd U i l w E hE)
  apply le_of_eq
  congr 1
  rw [← hsum,← ha,mul_div_assoc,hν]
  ring

#print axioms integer_coeff
#print axioms Represents.tracks
end Cyclic.Orders.Relative
end
