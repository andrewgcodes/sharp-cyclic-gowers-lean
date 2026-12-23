import OrdersPromoteFlagDefs
import OrdersFibreExactFourCenter
import OrdersFibreNearFourDefs

/-! Extend one fractional character from its prescribed patch by a
periodic Lipschitz cutoff. The patch may touch a chart boundary. -/
noncomputable section
namespace Cyclic.Orders.Flag.Fraction
open NearFour.Exact Gowers
open Control.Period (phase_norm)
open scoped Classical
set_option autoImplicit false
variable {p : ℕ} [NeZero p] {a c : ℝ}

def cutoff (u : ℝ) := min 1 (max 0 (2-8*|u|))

lemma cut_bounds (u : ℝ) : 0 ≤ cutoff u ∧ cutoff u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma cut_unit {u : ℝ} (h : |u| ≤ 1/8) : cutoff u = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

lemma cut_zero {u : ℝ} (h : 1/4 ≤ |u|) : cutoff u = 0 := by
  unfold cutoff
  rw [max_eq_left (by linarith),min_eq_right zero_le_one]

lemma cut_lip (u v : ℝ) : |cutoff u - cutoff v| ≤ 8*|u-v| := by
  unfold cutoff
  rw [min_comm 1,min_comm 1,max_comm 0,max_comm 0]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by rw [sub_self,abs_zero];positivity))
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),abs_sub_comm |v|]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (by norm_num)

def localWave (a b u : ℝ) := (cutoff u:ℂ) * e (a*(u+b))

lemma wave_norm (a b u : ℝ) : ‖localWave a b u‖ ≤ 1 := by
  rw [localWave,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cut_bounds _).1]
  exact (cut_bounds _).2

lemma wave_lip (ha : |a| ≤ 1) (b u v : ℝ) :
    ‖localWave a b u - localWave a b v‖ ≤ 16*|u-v| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((cutoff u:ℂ)*e (a*(v+b))) _).trans ?_
  rw [localWave,localWave,← mul_sub,← sub_mul,norm_mul,norm_mul,phase_norm,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (cut_bounds _).1]
  have h := NearFour.phase_lip (a*(u+b)) (a*(v+b))
  rw [← mul_sub,add_sub_add_right_eq_sub,abs_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) ha) (by norm_num : (0:ℝ) ≤ 8))
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (cut_bounds u).2).trans h')
    (cut_lip u v)).trans_eq (by ring)

lemma step_small (hp : 8 < p) : center (1 : ZMod p) = 1/(p:ℝ) := by
  have hp' : (8:ℝ) < p := by exact_mod_cast hp
  apply center_unique
  · have : Fact (1 < p) := ⟨by omega⟩
    rw [ZMod.toAddCircle_apply,ZMod.val_one,Nat.cast_one]
  rw [abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity : (0:ℝ)<p)]
  linarith

lemma wave_step (ha : |a| ≤ 1) (b : ℝ) (x : ZMod p) :
    ‖localWave a b (center (x+1)) - localWave a b (center x)‖ ≤ 16/(p:ℝ) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rcases le_or_gt p 8 with h|h
  · refine (norm_sub_le _ _).trans ((add_le_add (wave_norm _ _ _) (wave_norm _ _ _)).trans ?_)
    rw [le_div_iff₀ hp]
    linarith only [show (p:ℝ) ≤ 8 by exact_mod_cast h]
  have hh : |center (1:ZMod p)| < 1/8 := by
    rw [step_small h,abs_of_nonneg (by positivity),div_lt_iff₀ hp]
    linarith only [show (8:ℝ)<p by exact_mod_cast h]
  by_cases hu : 1/4 ≤ |center x| ∧ 1/4 ≤ |center (x+1)|
  · simp only [localWave,cut_zero hu.1,cut_zero hu.2,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
    positivity
  have he : center (x+1) - center x = center (1:ZMod p) := by
    push Not at hu
    rcases lt_or_ge |center x| (1/4) with h₁|h₁
    · have ht : |center x + center (1:ZMod p)| < 1/2 := (abs_add_le _ _).trans_lt (by linarith)
      rw [center_add ht,add_sub_cancel_left]
    have ht : |center (x+1) - center (1:ZMod p)| < 1/2 :=
      (abs_sub _ _).trans_lt (by linarith only [hu h₁,hh])
    have h₂ := center_sub ht
    rw [add_sub_cancel_right] at h₂
    linarith
  apply (wave_lip ha b _ _).trans
  rw [he,step_small h,abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

theorem extend_patch (p : ℕ) [NeZero p] (c : ℝ) (ha : |a| ≤ 1) :
    ∃ f : ZMod p → ℂ, Bdd f ∧ (∀ x, ‖f (x+1) - f x‖ ≤ 16/(p:ℝ)) ∧
      ∀ x, |center x-c| ≤ 1/16 → f x = e (a*center x) := by
  by_cases h : ∃ z : ZMod p, |center z-c| ≤ 1/16
  · obtain ⟨z,hz⟩ := h
    refine ⟨fun x => localWave a (center z) (center (x-z)),fun _ => wave_norm _ _ _,?_,?_⟩
    · intro x; dsimp only; rw [add_sub_right_comm]; exact wave_step ha _ _
    intro x hx
    have he : |center x-center z| ≤ 1/8 := by
      rw [abs_sub_comm] at hz
      linarith only [abs_sub_le (center x) c (center z),hx,hz]
    dsimp only
    rw [localWave,center_sub (he.trans_lt (by norm_num)),cut_unit he,sub_add_cancel,
      Complex.ofReal_one,one_mul]
  refine ⟨fun _ => 0,by intro x;simp,fun x => by simp;positivity,fun x hx => (h ⟨x,hx⟩).elim⟩

#print axioms extend_patch
end Cyclic.Orders.Flag.Fraction
end
