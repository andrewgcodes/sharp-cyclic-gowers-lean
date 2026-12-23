import OrdersNetworkHaarDefs
import OrdersQuantDefs

/-! A bounded lift of a quotient cube and bounded right changes
in both directions between this lift and prescribed representatives. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
set_option autoImplicit false
variable {d k : ℕ} {G : Model d}

theorem CubeMod.coherent {c : Vertex k → Vec d} (h : G.CubeMod c) :
    ∃ g, G.Cube g ∧ (∀ u, ‖g u‖ ≤ (2:ℝ)^k) ∧ ∀ u, G.EquivMod (g u) (c u) := by
  have hq : (fun u => G.project (c u)) ∈ G.cubes k := by
    obtain ⟨x,hx,he⟩ := h
    exact ⟨x,hx,fun u => G.project_eq.mpr (he u)⟩
  obtain ⟨x,hx,he⟩ := G.cubeChart_surj k hq
  refine ⟨Sampling.decode G k x,Sampling.decode_cube _ _ _,?_,
    fun u => G.project_eq.mp (congrFun he u)⟩
  intro u
  have hb := (cell_mem _).mp hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  unfold Sampling.decode
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _s : Sampling.Terms k (G.w i), (1:ℝ))
  · refine sum_le_sum fun s _ => ?_
    by_cases hsu : s.val ⊆ u
    · rw [mono,if_pos hsu,mul_one,Real.norm_of_nonneg (hb _).1]
      exact (hb _).2.le
    simp [mono,hsu]
  have hc : Fintype.card (Sampling.Terms k (G.w i)) ≤ 2^k :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Vertex])
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

private lemma change_bound {M : ℝ} {L r : ℕ} (hG : G.ChartBound M)
    (hM : M = (2:ℝ)^L)
    {x y : Vec d} (hx : ‖x‖ ≤ (2:ℝ)^(L*r)) (hy : ‖y‖ ≤ (2:ℝ)^(L*r)) :
    ‖G.mul (G.inv x) y‖ ≤ (2:ℝ)^(L*(1+(1+r*(G.step+1))*(G.step+1))) := by
  subst M
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  have hg := hG.inv_bound _ (one_le_pow₀ htwo (n := L*r)) x hx
  have he (s : ℕ) : (2:ℝ)^L * (2^(L*s))^(G.step+1) = 2^(L*(1+s*(G.step+1))) := by
    rw [← _root_.pow_mul,← _root_.pow_add]
    congr 1
    ring
  rw [he] at hg
  rw [← he]
  refine hG.mul_bound _ (one_le_pow₀ htwo) _ _ hg (hy.trans (pow_le_pow_right₀ htwo ?_))
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem coherent_bound (e k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ {L d : ℕ}, 2 ≤ L →
    ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
    ∀ {c : Vertex k → Vec d}, G.CubeMod c → (∀ u, ‖c u‖ ≤ (2:ℝ)^L) →
    ∃ g, G.Cube g ∧ (∀ u, ‖g u‖ ≤ (2:ℝ)^(L^C)) ∧ (∀ u, G.EquivMod (g u) (c u)) ∧
      (∀ u, ‖G.mul (G.inv (g u)) (c u)‖ ≤ (2:ℝ)^(L^C)) ∧
      (∀ u, ‖G.mul (G.inv (c u)) (g u)‖ ≤ (2:ℝ)^(L^C)) := by
  let r := k+1
  let t := 1 + (1 + r*(e+1))*(e+1)
  refine ⟨t+1,by omega,?_⟩
  intro L d hL G hs hc c hq hb
  obtain ⟨g,hg,hu,he⟩ := hq.coherent
  have htwo : (1:ℝ) ≤ 2 := by norm_num
  have hr : r ≤ t := by unfold t; nlinarith [Nat.zero_le (r*e*e)]
  have ht : L*t ≤ L^(t+1) := by
    rw [_root_.pow_succ,mul_comm]
    exact Nat.mul_le_mul_right L (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hL t))
  have hx (u) : ‖g u‖ ≤ (2:ℝ)^(L*r) := (hu u).trans (pow_le_pow_right₀ htwo
    (by unfold r; nlinarith))
  have hy (u) : ‖c u‖ ≤ (2:ℝ)^(L*r) := (hb u).trans (pow_le_pow_right₀ htwo
    (by unfold r; nlinarith))
  refine ⟨g,hg,fun u => (hx u).trans (pow_le_pow_right₀ htwo
    ((Nat.mul_le_mul_left L hr).trans ht)),he,?_,?_⟩
  · intro u
    have h := change_bound hc rfl (hx u) (hy u)
    rw [hs] at h
    exact h.trans (pow_le_pow_right₀ htwo ht)
  · intro u
    have h := change_bound hc rfl (hy u) (hx u)
    rw [hs] at h
    exact h.trans (pow_le_pow_right₀ htwo ht)

#print axioms CubeMod.coherent
#print axioms coherent_bound
end Cyclic.Orders.Nil.Model
