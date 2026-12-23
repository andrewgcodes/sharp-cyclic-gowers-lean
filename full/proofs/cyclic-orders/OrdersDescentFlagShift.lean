import OrdersDescentFlagTuple

/-! A small full displacement reconstructs the literal projected
increment. Only the remainders of the rounded rows enter its norm
bound, with no dependence on the size of either original map. -/
noncomputable section
namespace Cyclic.Orders.Flag.Recover
open NearFour NearFour.Exact NearFour.Exact.Fast
open Nil (integral integral_zero)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {B W : ℝ} (P : Projection γ χ u q B W M)

lemma scale_bound (hn : 2 ≤ n) (hm : m ≤ n) (hu : u ≤ n) (hq : q ≤ n) :
    scale (m+u) q ≤ (2:ℝ)^(2*n) := by
  have h1 : 1+(m+u)+q ≤ 4*n := by omega
  have h2 : 4 ≤ 2^n := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hn)
  rw [two_mul,pow_add]
  unfold scale
  exact_mod_cast h1.trans (Nat.mul_le_mul h2 Nat.lt_two_pow_self.le)

lemma point_bound (Z : ZMod p → Vec m) (hz : Lifts n Z) (x) : ‖base P Z x‖ ≤ (2:ℝ)^n := by
  have hh : 1/2 ≤ (2:ℝ)^n := (by norm_num : (1:ℝ)/2 ≤ 1).trans (one_le_pow₀ (by norm_num))
  rw [base,point,Prod.norm_def,Prod.norm_def,letters,pair_norm,Prod.norm_def]
  exact max_le (max_le (Guard.bound hz _) ((Guard.wrap_bound _).trans hh))
    (max_le ((Guard.wrap_bound _).trans hh) ((Guard.wrap_bound _).trans hh))

lemma point_edge (Z : ZMod p → Vec m) (hz : Lifts n Z) (s h) :
    ‖point P h (edge Z s h)‖ ≤ 2*(2:ℝ)^n := by
  have hh : 1/2 ≤ 2*(2:ℝ)^n := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
  rw [point,Prod.norm_def,Prod.norm_def,letters,pair_norm,Prod.norm_def]
  exact max_le (max_le (Guard.edge_bound hz _ _) ((Guard.wrap_bound _).trans hh))
    (max_le ((Guard.wrap_bound _).trans hh) ((Guard.wrap_bound _).trans hh))

lemma tuple_bound (hz : Lifts n Z) (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) (x) :
    ‖tuple P Z x‖ ≤ (2:ℝ)^(20*n) := by
  refine (pack_bound _ _ _).trans ((mul_le_mul (scale_bound hn hz.size hu hq)
    (point_bound P _ hz x) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma corr_bound (hz : Lifts n Z) (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) (s h) :
    ‖corr P Z s h‖ ≤ (2:ℝ)^(20*n) := by
  have h₁ : ‖offset P Z (s,h)‖ ≤ (2:ℝ)^2 * 2^n := by
    exact (norm_sub_le _ _).trans ((add_le_add (point_bound P _ hz h)
      (point_edge P _ hz s h)).trans (by linarith [show 0 < (2:ℝ)^n by positivity]))
  rw [corr,norm_neg]
  refine (pack_bound _ _ _).trans ((mul_le_mul (scale_bound hn hz.size hu hq) h₁
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable (Q : Projection γ χ u q ((2:ℝ)^n) W M)

theorem shift (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x))
    (hn : 2 ≤ n) (hu : u ≤ n) (hq : q ≤ n) {ν : Fin (dim m u q) → ZMod p}
    (hν : ∀ x, Congruent ν x (tuple Q Z x))
    (y) (h₁ : Bohr γ (eps (20*n)) y) (h₂ : Bohr χ (eps (20*n)) y) :
    visible Q (centered ν y) = centered γ y ∧ active Q (centered ν y) = centered γ y ∧
      ‖centered ν y‖ ≤ (2:ℝ)^(20*n) * max ‖centered γ y‖ ‖centered χ y‖ := by
  have hh : ‖Fast.full γ χ y‖ ≤ eps (20*n) := by
    rw [Fast.full,Prod.norm_def]
    exact max_le (chars_bound _ (eps_pos _).le h₁) (chars_bound _ (eps_pos _).le h₂)
  have hl : eps (20*n) ≤ ((2:ℝ)^n)⁻¹ := by
    simpa only [eps,one_div] using eps_le (show n ≤ 20*n by omega)
  obtain ⟨hs,hx⟩ := step_fit Q y (hh.trans hl)
  have ht := (difference hs (base_fit Q hc y)).pack
  rw [map_sub] at ht
  have hb : ‖pack Q.R Q.dual (step Q y)‖ ≤ (2:ℝ)^(3*n) * ‖Fast.full γ χ y‖ := by
    refine (pack_bound _ _ _).trans ((mul_le_mul (scale_bound hn hz.size hu hq)
      (step_norm Q (one_le_pow₀ (by norm_num)) _) (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [← mul_assoc,← pow_add,show 2*n+n = 3*n by omega]
  have hlt : ‖pack Q.R Q.dual (step Q y)‖ < 1/2 := by
    refine hb.trans_lt ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt ?_)
    rw [eps,← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by norm_num),
      one_mul,← pow_succ]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have he : centered ν y = pack Q.R Q.dual (step Q y) := small (hν y) ht hlt
  rw [he]
  have hr := (readout_pack Q _).trans hx
  exact ⟨congrArg Prod.fst hr,congrArg Prod.snd hr,
    hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega : 3*n ≤ 20*n)) (norm_nonneg _))⟩

#print axioms shift
end Cyclic.Orders.Flag.Recover

namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
set_option autoImplicit false
variable {p m d n M : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {Z : ZMod p → Vec m} {W : ℝ}

lemma Projected.slot_card (P : Projected n M γ χ Z W) {r : ℕ} (s : X p r) :
    (Cube.values (fun z : X p r × Fin r =>
      (P.lift (z.1 z.2) + P.corr (s z.2) (z.1 z.2)) - P.lift (z.1 z.2))).card ≤ 2^n := by
  have hs : Cube.values (fun z : X p r × Fin r =>
      (P.lift (z.1 z.2) + P.corr (s z.2) (z.1 z.2)) - P.lift (z.1 z.2)) ⊆
        Cube.values (Function.uncurry P.corr) := by
    let _ : DecidableEq (Vec P.k) := Classical.typeDecidableEq _
    intro v hv
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hv
    rw [add_sub_cancel_left]
    exact Cube.value_mem _ (s z.2,z.1 z.2)
  exact (Finset.card_le_card hs).trans P.card

#print axioms Projected.slot_card
end Cyclic.Orders.Flag
end
