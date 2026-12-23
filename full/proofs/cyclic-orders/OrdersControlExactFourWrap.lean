import OrdersControlExactFourTaper
import OrdersMomentsPatterns

/-! Count a strip of width twice the chosen margin. Only nonzero
characters need a permutation argument. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace CenterGuard
open Sharp (eps)
variable {p d L : ℕ}

open Finset

lemma count_interval {a b : ℝ} (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b+1-a := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊b⌋+1-⌈a⌉
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h,Int.cast_sub,Int.cast_add,Int.cast_one]
    linarith [Int.floor_le b,Int.le_ceil a]
  rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
  linarith

def strip (δ : ℝ) (x : ZMod p) := 1/2 - δ ≤ |center x|

lemma strip_mem [NeZero p] {δ : ℝ} (x : ZMod p) (hx : strip δ x) :
    (x.val : ℤ) ∈ Icc ⌈(1/2-δ)*p⌉ ⌊(1/2+δ)*p⌋ := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hv : (x.val:ℝ) / p < 1 := (div_lt_one hp).mpr (Nat.cast_lt.mpr x.val_lt)
  have hz : 0 ≤ (x.val:ℝ) / p := by positivity
  rw [strip,center,abs_sub_round_eq_min,Int.fract_eq_self.mpr ⟨hz,hv⟩,le_min_iff] at hx
  rw [mem_Icc,Int.ceil_le,Int.le_floor,Int.cast_natCast,← le_div_iff₀ hp,← div_le_iff₀ hp]
  exact ⟨hx.1,by linarith [hx.2]⟩

lemma strip_mass [Fact (Nat.Prime p)] {δ : ℝ} (hδ : 0 ≤ δ) (ht : δ < 1/2)
    (hp : 1 ≤ δ*(p:ℝ)) (a : ZMod p) :
    Cube.pr (fun x => strip δ (a*x)) ≤ 3*δ := by
  by_cases ha : a = 0
  · have hz : ¬ strip δ (0 : ZMod p) := by simp [strip];linarith
    rw [Gowers.pr_expect]
    simpa [ha,hz] using (show 0 ≤ 3*δ by positivity)
  let S := univ.filter fun x => strip δ (a*x)
  have hmap : S.card ≤ (Icc ⌈(1/2-δ)*p⌉ ⌊(1/2+δ)*p⌋).card := by
    apply card_le_card_of_injOn (fun x => ((a*x).val : ℤ))
    · intro x hx
      exact strip_mem _ (mem_filter.mp hx).2
    intro x _ y _ he
    exact mul_left_cancel₀ ha (ZMod.val_injective p (Int.ofNat_inj.mp he))
  have hh := count_interval (a := (1/2-δ)*p) (b := (1/2+δ)*p)
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hn := (Nat.cast_le (α := ℝ) |>.mpr hmap).trans hh
  rw [Gowers.pr_expect,expect_eq_sum_div_card,sum_boole,card_univ,ZMod.card,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos p))]
  exact hn.trans (by linarith)

def bad (U : Fin d → ZMod p) (δ : ℝ) (x : ZMod p) := ∃ i, strip δ (U i*x)

lemma mass [Fact (Nat.Prime p)] (hL : 2 ≤ L) (hd : d ≤ 2^L) (hp : 2^(4*L) ≤ p)
    (U : Fin d → ZMod p) : Cube.pr (bad U (eps (4*L))) ≤ eps L := by
  let δ := eps (4*L)
  have ht : δ < 1/2 := (eps_le (show 2 ≤ 4*L by omega)).trans_lt (by norm_num [eps])
  have hs : 1 ≤ δ * (p:ℝ) := by
    rw [show δ = 1/(2:ℝ)^(4*L) from rfl,one_div,inv_mul_eq_div,one_le_div (by positivity)]
    exact_mod_cast hp
  have h := Cube.pr_union_bound (P := fun i x => strip δ (U i*x))
    (fun i => strip_mass (eps_pos _).le ht hs (U i))
  apply h.trans
  rw [Counting.size,Fintype.card_fin]
  change (d:ℝ)*(3*(1/(2:ℝ)^(4*L))) ≤ 1/2^L
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hc : 3 ≤ (2:ℝ)^(2*L) := le_trans (by norm_num : (3:ℝ) ≤ 2^2)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hd' : (d:ℝ) ≤ 2^L := by exact_mod_cast hd
  calc
    _ ≤ 2^L * (2:ℝ)^(2*L) * 2^L := by gcongr
    _ = _ := by rw [← pow_add,← pow_add,show L+2*L+L = 4*L by omega]

#print axioms mass
end CenterGuard
end Cyclic.Orders.NearFour.Exact
end
