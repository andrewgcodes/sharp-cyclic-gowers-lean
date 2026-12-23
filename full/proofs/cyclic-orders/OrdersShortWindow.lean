import OrdersShortWindowLift

/-! The quarter-window density is at least one fourth for every
nonzero period. The Gowers mean bound gives the common window event
at all vertices, with no constant loss depending on the period. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {s M d : ℕ} [NeZero M]

namespace Window

def quarter (x : ZMod M) : ℝ := if 4*x.val < M then 1 else 0

lemma density (M : ℕ) [NeZero M] : (1:ℝ)/4 ≤ 𝔼 x : ZMod M, quarter x := by
  let f := fun i : ℕ => (i : ZMod M)
  let I := range ((M+3)/4)
  have hv (i : ℕ) (hi : i ∈ I) : (f i).val = i := by
    have := mem_range.mp hi
    exact ZMod.val_natCast_of_lt (by omega)
  have hf : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj he
    have hh := congrArg ZMod.val he
    rwa [hv i hi,hv j hj] at hh
  have hl (x : ZMod M) (hx : x ∈ I.image f) : 1 ≤ quarter x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    rw [quarter,hv _ hi,if_pos (by omega)]
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  calc
    _ ≤ ∑ _ ∈ I.image f, (1:ℝ) := by
      rw [sum_const,card_image_of_injOn hf,nsmul_eq_mul,mul_one,card_range]
      have hm : (M:ℝ) ≤ 4*↑((M+3)/4) := by exact_mod_cast (show M ≤ 4*((M+3)/4) by omega)
      linarith
    _ ≤ ∑ x ∈ I.image f, quarter x := sum_le_sum hl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
      unfold quarter
      split <;> norm_num

omit [NeZero M] in
lemma mask (h : Fin s → ZMod M) (x : ZMod M) :
    (∏ w : Vertex s, quarter (Gowers.vertex h x w)) = if wGood h x then 1 else 0 := by
  by_cases hh : wGood h x
  · rw [if_pos hh]
    exact prod_eq_one fun w _ => if_pos (hh w)
  rw [if_neg hh]
  unfold wGood at hh
  push Not at hh
  obtain ⟨w,hw⟩ := hh
  exact prod_eq_zero (mem_univ w) (if_neg (not_lt.mpr hw))

lemma power (s M : ℕ) [NeZero M] (hs : 1 ≤ s) :
    Gowers.U s (fun x : ZMod M => (quarter x : ℂ)) ^ (2^s) =
      𝔼 h : Fin s → ZMod M, 𝔼 x, if wGood h x then (1:ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [Gowers.U_pow hs,Gowers.mixed]
  simp only [Complex.ofReal_expect,Gowers.cube_real,mask]

end Window

theorem wGood_mass (s M : ℕ) [NeZero M] (hs : 1 ≤ s) :
    Sharp.eps (2 * 2^s) ≤ 𝔼 h : Fin s → ZMod M, 𝔼 x, if wGood h x then (1:ℝ) else 0 := by
  have ht := Gowers.U_mean_le s (fun x : ZMod M => (Window.quarter x : ℂ))
  rw [← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs] at ht
  have hu := (Window.density M).trans ((le_abs_self _).trans ht)
  rw [← Window.power s M hs,Sharp.eps,pow_mul,← one_pow (2^s) (M := ℝ),← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact hu) _

#print axioms Window.density
#print axioms wGood_mass
#print axioms wGood_cube
end Cyclic.Orders.Nil
end
