import OrdersGowersExactFourInterfaces
import OrdersGowersExactFourRound

/-! Measure an unrestricted scalar coefficient by a clock coordinate
and the character associated to its rounded frequency. An integral
passive coordinate needs only the resulting error bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Cube (pr pr_mono)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Start
variable {p n L d m e r s A t : ℕ} {B : ℝ}


def character (p : ℕ) (u : ℝ) : ZMod p := (round ((p:ℝ)*u) : ZMod p)
def shift (p : ℕ) (u a b : ℝ) : ℝ := (round ((p:ℝ)*u):ℝ) * a - b

lemma integer_shift [NeZero p] (u a b : ℝ) (y : ZMod p)
    (ha : ∃ z : ℤ, a - (y.val:ℝ)/p = z)
    (hb : ∃ z : ℤ, b - ((character p u*y).val:ℝ)/p = z) :
    ∃ z : ℤ, shift p u a b = z := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  let k := round ((p:ℝ)*u)
  obtain ⟨t,ht⟩ := turn_of_cast (d := k*(y.val:ℤ)) (a := character p u*y)
    (by simp [character,k])
  rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc] at ht
  refine ⟨k*i+t-j,?_⟩
  change (k:ℝ) * a - b = _
  rw [Int.cast_sub,Int.cast_add,Int.cast_mul,← hi,← hj,← ht]
  ring

lemma one_readout [NeZero p] (u a b : ℝ) (y : ZMod p)
    (ha : ∃ z : ℤ, a - (y.val:ℝ)/p = z)
    (hb : ∃ z : ℤ, b - ((character p u*y).val:ℝ)/p = z)
    (ha' : |a| ≤ B) (hb' : |b| ≤ B)
    (v q : ℝ) (hv : |v| ≤ (2:ℝ)^n) (hq : ∃ z : ℤ, v-q = z) :
    ∃ z : ℤ, |a*p*(u*v) - shift p u a b * q - z| ≤ (B+B)*2^n := by
  obtain ⟨i,hi⟩ := integer_shift u a b y ha hb
  obtain ⟨z,hz⟩ := hq
  refine ⟨i*z,?_⟩
  rw [Int.cast_mul,← hi,← hz]
  have hm : |((p:ℝ)*u-(round ((p:ℝ)*u):ℝ))*a + b| ≤ B+B := by
    apply (abs_add_le _ _).trans (add_le_add _ hb')
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((abs_sub_round _).trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans ha'
  have he : a*p*(u*v) - shift p u a b*q - shift p u a b*(v-q) =
      (((p:ℝ)*u-(round ((p:ℝ)*u):ℝ))*a + b) * v := by unfold shift; ring
  rw [he,abs_mul]
  exact mul_le_mul hm hv (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans ha') ((abs_nonneg _).trans hb'))

lemma block [NeZero p] (u b : Vec d) (a : ℝ) (y : ZMod p)
    (ha : ∃ z : ℤ, a - (y.val:ℝ)/p = z)
    (hb : ∀ i, ∃ z : ℤ, b i - ((character p (u i)*y).val:ℝ)/p = z)
    (ha' : |a| ≤ B) (hb' : ∀ i, |b i| ≤ B)
    (v q : Vec d) (hv : ∀ i, |v i| ≤ (2:ℝ)^n) (hq : ∀ i, ∃ z : ℤ, v i-q i = z) :
    ∃ z : ℤ, |a*p*(∑ i, u i*v i) - (∑ i, shift p (u i) a (b i)*q i) - z| ≤
      d*((B+B)*2^n) := by
  choose z hz using fun i => one_readout (u i) a (b i) y ha (hb i) ha' (hb' i)
    (v i) (q i) (hv i) (hq i)
  refine ⟨∑ i, z i,?_⟩
  rw [Int.cast_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  simpa only [Fintype.card_fin] using sum_bound _ hz

lemma initial_value [NeZero p] (ξ y : ZMod p) (w : ℝ) (U : Vec d) (W : Vec e)
    (v : Vec d) (z : Fin e → ℤ) (Q : Vec d) (P : ℝ) (u : Vec d) (b : Vec e)
    (ha : ∃ i : ℤ, w - (y.val:ℝ)/p = i)
    (hu : ∀ i, ∃ j : ℤ, u i - ((character p (U i)*y).val:ℝ)/p = j)
    (hb : ∀ i, ∃ j : ℤ, b i - ((character p (W i)*y).val:ℝ)/p = j)
    (ha' : |w| ≤ B) (hu' : ∀ i, |u i| ≤ B) (hb' : ∀ i, |b i| ≤ B)
    (hv : ∀ i, |v i| ≤ (2:ℝ)^n) (hz : ∀ i, (z i).natAbs ≤ 2^n)
    (hq : ∀ i, ∃ j : ℤ, v i - Q i = j)
    (hξ : (ξ.val:ℝ)/p = P + (∑ i, U i * v i) + ∑ i, W i * (z i:ℝ)) :
    ∃ m : ℤ, |(ξ.val:ℝ)*y.val/p - (w*p*P + ∑ i, shift p (U i) w (u i)*Q i) - m| ≤
      ((d:ℝ)+e)*((B+B)*2^n) := by
  obtain ⟨j,hj⟩ := block U u w y ha hu ha' hu' v Q hv hq
  have hzi (i) : |(z i:ℝ)| ≤ (2:ℝ)^n := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast hz i
  obtain ⟨k,hk⟩ := block W b w y ha hb ha' hb' (fun i => (z i:ℝ)) 0 hzi
    (fun i => ⟨z i,by simp⟩)
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,sub_zero] at hk
  obtain ⟨a,he⟩ := ha
  have hξ' : (ξ.val:ℝ) = (P + (∑ i, U i * v i) + ∑ i, W i * (z i:ℝ)) * p :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))).mp hξ
  refine ⟨j+k-(ξ.val:ℤ)*a,?_⟩
  rw [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,← he,add_mul (d:ℝ) (e:ℝ)]
  apply le_trans _ ((abs_add_le _ _).trans (add_le_add hj hk))
  apply le_of_eq
  congr 1
  rw [mul_div_assoc,hξ']
  ring

#print axioms initial_value
end Start
end Cyclic.Orders.NearFour.Exact.Test
end
