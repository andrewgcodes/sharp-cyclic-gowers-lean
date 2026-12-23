import OrdersNetworkFlagLast
import OrdersDropFlag

/-! Simultaneous smoothing, with possibly different probability
kernels in all r+1 positions. The final direction only tests P,
while each earlier direction tests P−P. -/

noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
variable {p r d n L : ℕ} [NeZero p]
namespace BoxSmooth

lemma average_cons (F : X p (r+1) → ℝ) :
    (𝔼 g, F g) = 𝔼 t, 𝔼 h, F (Fin.cons t h) := by
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_expect]
  exact Gowers.expect_cons (fun x => (F x:ℂ))

lemma last_axis (w : Fin r → ZMod p → ℝ) (u : ZMod p → ℝ)
    (f : ZMod p → ℂ) (P : Finset (ZMod p)) (hu : Large u P) :
    massSq P (conv w univ (spec f)) ≤
      4 * 𝔼 h : X p (r+1), ‖joint (Fin.cons u w) (avg f) h‖^2 := by
  rw [average_cons,expect_comm,mul_expect]
  unfold massSq
  apply expect_le_expect
  intro h _
  rw [← parseval (fun t => joint (Fin.cons u w) (avg f) (Fin.cons t h)),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro ξ hξ
  rw [estimate_hat,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have hh := pow_le_pow_left₀ (by norm_num) (hu ξ hξ) 2
  linarith only [hh]

theorem simultaneous {w : Fin r → ZMod p → ℝ} (hw : Valid w)
    {f : ZMod p → ℂ} (hf : Bdd f) (P : Finset (ZMod p)) (hl : ∀ i, Large (w i) (P-P))
    {u : ZMod p → ℝ} (hu : Large u P) :
    (𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4) ^ (4^r) ≤
      2^(loss r+2) * 𝔼 h : X p (r+1), ‖joint (Fin.cons u w) (avg f) h‖^2 := by
  apply (all_axes (@one_axis) hw hf P hl).trans
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by norm_num; exact last_axis w u f P hu) (by positivity)

omit [NeZero p] in
lemma constant_cons (w : ZMod p → ℝ) :
    (Fin.cons w (fun _ : Fin r => w) : Fin (r+1) → ZMod p → ℝ) = fun _ => w := by
  funext i; cases i using Fin.cases <;> simp

def cost (r : ℕ) := 4^r + (loss r+2)

lemma cost_pos (r : ℕ) : 1 ≤ cost r := Nat.le_trans (by omega : 1 ≤ loss r+2) (Nat.le_add_left _ _)

theorem dyadic (r : ℕ) (hn : 1 ≤ n) {f : ZMod p → ℂ} (hf : Bdd f)
    (P : Finset (ZMod p)) (hP : eps n ≤ 𝔼 h : X p r, ∑ ξ ∈ P, ‖hat (der f h) ξ‖^4)
    (w : ZMod p → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : (𝔼 x, w x) = 1)
    (hl : Large w (P-P)) (hu : Large w P) :
    eps (cost r * n) ≤ 𝔼 h : X p (r+1), ‖blur w (avg f) h‖^2 := by
  have h := (pow_le_pow_left₀ (eps_pos _).le hP (4^r)).trans
    (simultaneous (w:=fun _ => w) ⟨fun _ => hw,fun _ => hm⟩ hf P (fun _ => hl) hu)
  rw [constant_cons,← eps_pow] at h
  have hs : n*4^r+(loss r+2) ≤ cost r*n := by
    rw [cost,add_mul,mul_comm n]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hn) _
  refine (eps_le hs).trans ?_
  rw [eps,pow_add,← div_div,div_le_iff₀' (by positivity)]
  exact h

#print axioms last_axis
#print axioms simultaneous
#print axioms dyadic
end BoxSmooth
end Cyclic.Orders.Flag
end
