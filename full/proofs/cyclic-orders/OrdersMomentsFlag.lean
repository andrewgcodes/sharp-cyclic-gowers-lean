import OrdersMomentsFlagSelect
import OrdersMomentsFlagFixed

/-! A common patch at every corner, with all integer differences frozen
on the full joint support. The bit and density losses are linear in n. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

open CenterGuard Gowers

theorem patches (r : ℕ) : Patches r := by
  refine ⟨Patch.loss r,by unfold Patch.loss;omega,?_⟩
  intro n hn
  refine ⟨2^(4*(n+r)),?_⟩
  intro p _ hp m hm U E y hE hInt hbd
  obtain ⟨_,h₅,h₄,hD,h₁,h₂⟩ := Patch.estimates hn hm r
  let l := Patch.loss r*n
  let B : ℝ := 2^l
  have hb : (32:ℝ) ≤ B := (by norm_num : (32:ℝ) ≤ 2^5).trans
    (pow_le_pow_right₀ (by norm_num) h₅)
  have hb' : (2:ℝ)^(4*(n+r)) ≤ B := pow_le_pow_right₀ (by norm_num) h₄
  obtain ⟨c,hc⟩ := Patch.choose_pattern hn hm hp hb hb' U E hE
  let j := Patch.masks U B c
  let F := fun h => E h ∧ eps (1 + Patch.bits r m) ≤ Cube.pr (Patch.core j h)
  have hj (w) : Patch U B (j w) := Patch.valid U _ (by linarith only [hb])
  refine ⟨j,F,hj,fun _ h => h.1,(eps_le h₁).trans hc,?_⟩
  intro h hh
  refine ⟨(eps_le h₂).trans hh.2,?_⟩
  obtain ⟨x,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le hh.2)
  have hs (w) : j w (vertex h x w) ≠ 0 := (hx w).trans_ne one_ne_zero
  obtain ⟨D,hz,hd,he⟩ := Patch.fixed hj (hInt h hh.1) (hbd h hh.1) hs
  exact ⟨D,hz,fun w i => (hd w i).trans (Nat.pow_le_pow_right (by decide) hD),he⟩

#check patches
#print axioms patches
end Cyclic.Orders.Flag
end
