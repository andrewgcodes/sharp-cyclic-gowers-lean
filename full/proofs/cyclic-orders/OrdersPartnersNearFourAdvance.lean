import OrdersPartnersNearFourStep

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

variable {μ : Law ι} {U : ι → Law G} {Z : Law G} {L : ℝ} {s : ℕ}

def State (μ : Law ι) (U : ι → Law G) (Z : Law G) (L : ℝ) (s r : ℕ) :=
  Core μ (fun i => convPow (sym (U i)) r) Z
    (budgetJ L s) (budgetD (64*L) s) (budgetJ L s)

theorem seed (μ : Law ι) (U : ι → Law G) (N Z : Law G)
    (L : ℝ) (hz : Z.supply L) (hd : N.rd Z ≤ L) (hN : N.rd N ≤ L)
    (hm : N.cost (μ.bind (fun i => convPow (sym (U i)) r)) ≤ L) :
    State μ U Z L 0 r := by
  have hL := (N.rd_nonneg N).trans hN
  have e := Z.cost_le_twice_rd N
  have h : Z.rd N.opp = N.rd Z := by
    rw [rd,rd,dif,opp_opp,H_opp,dif,hz.1,conv_comm,add_comm Z.H]
  rw [h] at e
  apply (start μ _ N Z hz.1).mono
  · unfold budgetJ
    rw [Nat.cast_zero]
    linarith only [hm,hL]
  · unfold budgetD
    norm_num
  · unfold budgetJ
    rw [Nat.cast_zero]
    linarith only [hN,hd,hL,e]

lemma merge_J (hL : 2 ≤ L) (s : ℕ) (hq : ((s:ℝ)+10)^2 ≤ q) :
    budgetJ L s + 2*(2*(32*((s:ℝ)+10)*L)/((16*budgetN s:ℕ):ℝ) + 4/q) ≤ budgetJ L (s+1) := by
  apply le_trans _ (budgetJ_step (by linarith : 0 ≤ L) s).1
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (add_le_add_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 4) (by positivity) hq) _) ?_
  unfold budgetN
  push_cast
  have hs : 0 < (s:ℝ) + 10 := by positivity
  field_simp
  linarith

lemma merge_D (hL : 2 ≤ L) (s : ℕ) :
    2*budgetD (64*L) s + 2*(((16*budgetN s:ℕ):ℝ) * (32*((s:ℝ)+10)*L)) + budgetJ L s ≤
      budgetD (64*L) (s+1) := by
  have hL' : 0 ≤ L := by linarith
  apply le_trans _ (budgetD_step (show 0 ≤ 64*L by positivity) s)
  apply add_le_add
  · apply add_le_add_right
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (budgetN s))
      (mul_nonneg (show 0 ≤ (s:ℝ)+10 by positivity) hL')]
  · unfold budgetJ
    have hp : 1/((s:ℝ)+10) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) s]
    linarith only [mul_nonneg hL' (show 0 ≤ 2-1/((s:ℝ)+10) by linarith)]

theorem advance (hz : Z.supply L) (hL : 2 ≤ L)
    (hq : 16 ≤ q) (hg : Real.log (Fintype.card G) ≤ q) (hr : q^8 ≤ r)
    (ht : ((s:ℝ)+10)^2 ≤ q) (hf : State μ U Z L s (r*n)) :
    State (μ.prod μ) (merge U) Z L (s+1) n := by
  obtain ⟨N,hd,ha⟩ := hz.2 s
  have hL' : 0 ≤ L := by linarith
  have hb : 2*budgetJ L s + 2*budgetJ L s + 8*N.rd Z + 2/q ≤ 32*((s:ℝ)+10)*L := by
    have hq' : 2/q ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [hd,budgetJ_le hL' s,hL,hq',mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hL']
  let V := fun i => convPow (U i) n
  have hin : Core μ (fun i => convPow (sym (V i)) r) Z
      (budgetJ L s) (budgetD (64*L) s) (budgetJ L s) := by
    simp only [V,sym_pow,← convPow_mul, Nat.mul_comm n r]
    exact hf
  have hm : (sym ∘ merge V) = (fun i => convPow (sym (merge U i)) n) := by
    funext z
    simp only [V,Function.comp_apply,merge,← sym_pow,convPow_conv]
  have h := step hin N _ _ (16*budgetN s) (by unfold budgetN; positivity)
    hz.1 ha hb hq hg hr
  rw [hm] at h
  exact h.mono (merge_J hL s ht) (merge_D hL s) (budgetJ_step hL' s).2

#print axioms advance

end Cyclic.Orders.NearFour.Kernel
end
