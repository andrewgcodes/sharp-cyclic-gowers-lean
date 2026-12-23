import OrdersLowerFlagTone
import OrdersLowerExactFourBias

/-! A good fibre pays for the whole line test. Off the guarded section
only the small leakage of the positive kernel is charged. -/
noncomputable section
namespace Cyclic.Orders.Flag.Local
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d n L j a : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {w : ZMod p → ℝ} {g : ZMod p → ZMod p → ℂ}

theorem weighted (hw : Kernel (Fin.append γ χ) n L w) (hg : ∀ x, Bdd (g x))
    (hm : m ≤ 2^j) (hn : 2*j+6 ≤ n) (V : ZMod p → Vec m →ₗ[ℝ] ℝ)
    {b : ZMod p → ℂ} (hb : ∀ x, ‖b x‖ ≤ 1) {P : ZMod p → Prop}
    (h : ∀ x, P x → b x = 1 ∧ eps a ≤ energy γ χ j (g x) (V x)) :
    Cube.pr P * eps a - eps j ≤ 𝔼 x, ‖b x‖^2 * bias γ w (g x) (V x) := by
  have hpt (x : ZMod p) :
      (if P x then (1:ℝ) else 0) * eps a - eps j ≤
      ‖b x‖^2 * bias γ w (g x) (V x) := by
    have hq := bias_lower hw (hg x) hm hn (V x)
    by_cases hx : P x
    · obtain ⟨h₁,h₂⟩ := h x hx
      rw [if_pos hx,h₁,norm_one,one_pow,one_mul,one_mul]
      exact (sub_le_sub_right h₂ _).trans hq
    rw [if_neg hx,zero_mul]
    have hnon := (sub_le_sub_right (energy_nn _ _ _ _ _) (eps j)).trans hq
    apply le_trans _ (mul_le_mul_of_nonneg_left hnon (sq_nonneg _))
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonpos_right
      (pow_le_one₀ (norm_nonneg _) (hb x) (n := 2)) (sub_nonpos.mpr (eps_pos _).le))
  have he := expect_le_expect (s := univ) (fun x _ => hpt x)
  rwa [expect_sub_distrib,Fintype.expect_const,← expect_mul,← pr_expect] at he

theorem guarded {Z : ZMod p → Vec m} {k : ℕ} (hk : 2 ≤ k)
    (hz : Lifts k Z) (hs : StableGrid k Z) (hc : ∀ x, Congruent γ x (Z x))
    (hw : Kernel (Fin.append γ χ) n L w) (hg : ∀ x, Bdd (g x))
    (hj : 12*k+a+1 ≤ j) (hn : 2*j+6 ≤ n)
    (V : Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ) (s : ZMod p)
    {P : ZMod p → Prop} (hp : eps k ≤ Cube.pr P)
    (h : ∀ x, P x → eps a ≤ energy γ χ j (g x) (V (edge Z s x))) :
    ∃ (b : ZMod p → Vec m) (u : ZMod p → ℂ), Stable ((2:ℝ)^j) b u ∧
      (∀ x, Congruent γ x (b x)) ∧ eps j ≤ 𝔼 x, ‖u x‖^2 * bias γ w (g x) (V (b x)) := by
  obtain ⟨b,u,hb,hc',hh⟩ := Guard.edge_section hk hz hs hc s P hp
  refine ⟨b,u,HallProof.guarded_mono hb (by omega),hc',?_⟩
  have hm := hz.size.trans ((by omega : k ≤ j).trans Nat.lt_two_pow_self.le)
  apply le_trans _ (weighted (a := a) hw hg hm hn (fun x => V (b x)) hb.2.2.1
    (P := fun x => P x ∧ b x = edge Z s x ∧ u x = 1) (fun x hx =>
      ⟨hx.2.2, by rw [hx.2.1]; exact h x hx.1⟩))
  have he := mul_le_mul_of_nonneg_right hh (eps_pos a).le
  have hle : eps j ≤ eps (12*k+a) / 2 := by
    rw [show eps (12*k+a) / 2 = eps (12*k+a+1) by rw [eps,eps,pow_succ,← div_div]]
    exact eps_le hj
  rw [Return.eps_add] at hle
  linarith only [hle,he]

#print axioms guarded
end Cyclic.Orders.Flag.Local
end
