import GowersPadding
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
A fixed Lipschitz cutoff, a lower bound on every sufficiently fine grid,
and localization by the Gowers triangle inequality.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

variable {N : ℕ} [NeZero N]

def circleCut (t : AddCircle (1 : ℝ)) : ℝ :=
  max 0 (1/8 - dist t ↑((1:ℝ)/4))

theorem circleCut_lipschitz : LipschitzWith 1 circleCut := by
  have h := ((LipschitzWith.const ((1:ℝ)/8)).sub
    (LipschitzWith.dist_left (↑((1:ℝ)/4) : AddCircle (1:ℝ)))).const_max 0
  simpa only [zero_add] using! h

theorem circleCut_nonneg (t : AddCircle (1:ℝ)) : 0 ≤ circleCut t := le_max_left _ _

theorem circleCut_le (t : AddCircle (1:ℝ)) : circleCut t ≤ 1 := by
  apply max_le zero_le_one
  exact (sub_le_self _ dist_nonneg).trans (by norm_num)

theorem circleCut_near {t : AddCircle (1:ℝ)} (ht : t ∈ tsupport circleCut) :
    dist t ↑((1:ℝ)/4) ≤ 1/8 := by
  let s := {x : AddCircle (1:ℝ) | dist x ↑((1:ℝ)/4) ≤ 1/8}
  have hc : IsClosed s := isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hs : Function.support circleCut ⊆ s := by
    intro x hx
    change dist x ↑((1:ℝ)/4) ≤ 1/8
    by_contra! he
    exact hx (max_eq_left (sub_nonpos.mpr he.le))
  exact closure_minimal hs hc ht

theorem circleCut_support {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1)
    (ht : (x : AddCircle (1:ℝ)) ∈ tsupport circleCut) :
    x ∈ Set.Ioo (0:ℝ) (1/2) := by
  have he := circleCut_near ht
  obtain ⟨hx0,hx1⟩ := hx
  rw [dist_eq_norm, ← AddCircle.coe_sub] at he
  by_cases h : x ≤ 3/4
  · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one, abs_le]; constructor <;> linarith), abs_le] at he
    constructor <;> linarith
  · have heq : ((x-1/4-1:ℝ) : AddCircle (1:ℝ)) = ↑(x-1/4) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [← heq, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one, abs_le]; constructor <;> linarith), abs_le] at he
    linarith

theorem circleCut_middle {x : ℝ} (hx : x ∈ Set.Icc (3/16:ℝ) (5/16)) :
    1/16 ≤ circleCut ↑x := by
  obtain ⟨h1,h2⟩ := hx
  apply le_max_of_le_right
  rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one, abs_le]; constructor <;> linarith)]
  have hb : |x - 1/4| ≤ 1/16 := by rw [abs_le]; constructor <;> linarith
  linarith

def cutoff (x : ZMod N) : ℝ := circleCut ↑((x.val : ℝ) / N)

theorem cutoff_half (x : ZMod N) (hx : cutoff x ≠ 0) : Half x := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ht : (x.val : ℝ) / N ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one hn).mpr (Nat.cast_lt.mpr x.val_lt)⟩
  have hl := (circleCut_support ht (subset_tsupport circleCut hx)).2
  rw [div_lt_iff₀ hn] at hl
  unfold Half
  exact_mod_cast (show 2 * (x.val : ℝ) < N by linarith)

theorem cutoff_mean (hN : 16 ≤ N) :
    1/256 ≤ 𝔼 x : ZMod N, cutoff x := by
  let T := range ((N+15)/16)
  let a : ℕ → ZMod N := fun i => ↑(N/4 + i)
  have hv (i : ℕ) (hi : i ∈ T) : (a i).val = N/4 + i := by
    have := mem_range.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have ha : Set.InjOn a ↑T := by
    intro i hi j hj he
    have h := congrArg ZMod.val he
    rw [hv i hi, hv j hj] at h
    omega
  have he (x : ZMod N) (hx : x ∈ T.image a) : 1/16 ≤ cutoff x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    have hi1 : 3*N ≤ 16 * (a i).val := by rw [hv _ hi]; omega
    have hi2 : 16 * (a i).val ≤ 5*N := by rw [hv _ hi]; omega
    have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    apply circleCut_middle
    constructor
    · rw [le_div_iff₀ hn]
      have : 3*(N:ℝ) ≤ 16 * (a i).val := by exact_mod_cast hi1
      linarith
    · rw [div_le_iff₀ hn]
      have : 16*((a i).val:ℝ) ≤ 5*N := by exact_mod_cast hi2
      linarith
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  calc
    _ ≤ ∑ _ ∈ T.image a, (1:ℝ)/16 := by
      rw [sum_const, card_image_of_injOn ha, nsmul_eq_mul, show T = range ((N+15)/16) from rfl, card_range]
      have : (N:ℝ) ≤ ↑((N+15)/16) * (16:ℝ) := by
        exact_mod_cast (show N ≤ (N+15)/16*16 by omega)
      linarith
    _ ≤ ∑ x ∈ T.image a, cutoff x := sum_le_sum he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => circleCut_nonneg _

#print axioms circleCut_lipschitz
#print axioms circleCut_support
#print axioms cutoff_mean


theorem U_expect {α : Type} [Fintype α] (d : ℕ) (F : α → H → ℂ) :
    U d (fun x => 𝔼 a, F a x) ≤ 𝔼 a, U d (F a) := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, U_const_mul, norm_inv,
    Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (U_sum _ _) (by positivity)

theorem localization (d : ℕ) (f : H → ℂ) (ρ : H → ℝ) (hρ : ∀ x, 0 ≤ ρ x) :
    ∃ t, (𝔼 x, ρ x) * U d f ≤ U d (fun x => ρ x * f (t+x)) := by
  let A := fun t x => (ρ (t+x) : ℂ) * f x
  have hm (x : H) : (𝔼 t, A t x) = ↑(𝔼 t, ρ t) * f x := by
    rw [Complex.ofReal_expect, expect_mul]
    exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun _ => rfl
  have hu := U_expect d A
  simp only [hm, U_const_mul, Complex.norm_real, Real.norm_of_nonneg
    (expect_nonneg (fun x _ => hρ x))] at hu
  obtain ⟨t,_,ht⟩ := exists_le_of_le_expect univ_nonempty hu
  refine ⟨-t, ?_⟩
  rw [← U_translate d (fun x => ↑(ρ x) * f (-t+x)) t]
  simpa only [neg_add_cancel_left] using ht

def localize (f : ZMod N → ℂ) (t x : ZMod N) := (cutoff x : ℂ) * f (t+x)

theorem localize_large (hN : 16 ≤ N) (f : ZMod N → ℂ) :
    ∃ t, U 4 f / 256 ≤ U 4 (localize f t) := by
  obtain ⟨t,ht⟩ := localization 4 f cutoff (fun _ => circleCut_nonneg _)
  refine ⟨t, le_trans ?_ ht⟩
  rw [div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right (cutoff_mean hN) (U_nonneg _ _)

theorem localize_support (f : ZMod N → ℂ) (t : ZMod N) :
    HalfSupported (localize f t) := by
  intro x hx
  apply cutoff_half
  exact fun h => hx (by simp [localize, h])

omit [NeZero N] in
theorem localize_bound {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (t x : ZMod N) :
    ‖localize f t x‖ ≤ 1 := by
  rw [localize, norm_mul, Complex.norm_real, cutoff, Real.norm_of_nonneg (circleCut_nonneg _)]
  exact mul_le_one₀ (circleCut_le _) (norm_nonneg _) (hf _)

#print axioms localization
#print axioms localize_large

end Cyclic.Gowers
