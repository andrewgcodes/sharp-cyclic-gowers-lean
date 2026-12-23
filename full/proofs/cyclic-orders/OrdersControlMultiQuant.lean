import OrdersControlMultiTower
import OrdersControlQuantScale
import OrdersLayersQuant

/-! Uniform bounds for the iterated suspension. The exponents are
chosen before the dimension, the model and the input bit budget. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Period Quant

theorem suspend_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d,
      G.step = k → G.ChartBound ((2:ℝ)^B) →
        dim G ≤ B^c ∧ (H G).step = k ∧ (H G).ChartBound (cap B c) ∧
        ∀ (r : ℝ), 1 ≤ r → ∀ x, ‖x‖ ≤ r → ‖atTime G x 0‖ ≤ cap B c * r^(k+1) := by
  obtain ⟨C,hC⟩ := curve_bound k
  obtain ⟨a,ha,hs⟩ := seed k C
  obtain ⟨p,hp,hp'⟩ := Raw.chartBound_poly_all k
  let e := a + (k+(1+(k+1)))
  refine ⟨e+p,by omega,?_⟩
  intro d B hB hd G hg hG
  have hae : a ≤ e := Nat.le_add_right _ _
  obtain ⟨hsize,hcap⟩ := hs B hB
  have hdim : dim G ≤ B^a := by
    have h := dim_bound G
    rw [hg] at h
    exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _).trans hsize)
  have hdim' : (dim G:ℝ) ≤ cap B e := by
    refine le_trans ?_ (cap_mono hB hae)
    unfold cap
    exact_mod_cast hdim.trans (Nat.lt_two_pow_self.le)
  have hstep : (raw G).step = k := by change max 1 G.step = k; omega
  have hu (x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(raw G).mul x y‖ ≤ cap B e := by
    have hC' : CurveBound G.step C := hg.symm ▸ hC
    have h := raw_growth hC' hcap (cap_two hB a) (hG.mono (bits_le_cap hB ha)) hx hy
    rw [hg] at h
    exact h.trans (absorb_pow hB a _)
  obtain ⟨hc,henc,_⟩ := hp' (cap_two hB e) hdim' (raw G) hstep hu
  refine ⟨hdim.trans (Nat.pow_le_pow_right (by omega) (by omega)),hstep,
    hc.mono (absorb_pow hB e p),?_⟩
  intro r hr x hx
  have h := henc r hr x 0 hx (by simpa using zero_le_one.trans hr)
  rw [Raw.encode_zero,sub_zero,sub_zero] at h
  have hn : ‖atTime G x 0‖ ≤ ‖(raw G).encode x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [time_zero]
    exact norm_le_pi_norm _ _
  have := zero_le_one.trans hr
  refine hn.trans (h.trans ?_)
  rw [pow_succ r,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (absorb_pow hB e p) (by positivity)) hx
    (norm_nonneg _) (mul_nonneg (by unfold cap; positivity) (by positivity))

theorem tower_bound (k b : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d,
      G.step = k → G.ChartBound ((2:ℝ)^B) →
        ∃ m ≤ B^c, ∃ T : Model m, T.step = k ∧ T.ChartBound (cap B c) ∧
          ∃ U : Tower G b T, ∀ x, ‖x‖ ≤ 1 → ‖U.ev x 0‖ ≤ cap B c := by
  induction b with
  | zero =>
    refine ⟨1,le_rfl,fun {d B} hB hd G hs hG => ⟨d,by simpa,G,hs,
      hG.mono (bits_le_cap hB le_rfl),Tower.base G,fun x hx => ?_⟩⟩
    exact hx.trans (one_le_two.trans (cap_two hB 1))
  | succ b ih =>
    obtain ⟨c,hc,h⟩ := ih
    obtain ⟨a,ha,hs⟩ := suspend_bound k hk
    let e := a*c
    have he : a ≤ e := Nat.le_mul_of_pos_right _ hc
    have ht : e ≤ e+(k+2) := Nat.le_add_right _ _
    refine ⟨e+(k+2),by omega,?_⟩
    intro d B hB hd G hg hG
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs hB hd G hg hG
    have hB' : 2 ≤ B^a := hB.trans (Nat.le_self_pow (by omega) _)
    obtain ⟨m,hm,T,hT,hT',U,hU⟩ := h hB' h₁ (H G) h₂ h₃
    have heq : cap (B^a) c = cap B e := by rw [cap,cap,show e = a*c from rfl,pow_mul B]
    rw [← pow_mul] at hm
    rw [heq] at hT' hU
    refine ⟨m,hm.trans (Nat.pow_le_pow_right (by omega) ht),T,hT,
      hT'.mono (cap_mono hB ht),U.next, fun x hx => ?_⟩
    change ‖atTime G (U.ev x 0) 0‖ ≤ _
    have hp : 1 ≤ cap B e := one_le_two.trans (cap_two hB _)
    refine (h₄ _ hp _ (hU x hx)).trans (le_trans ?_ (absorb_pow hB e (k+2)))
    rw [pow_succ' (cap B e) (k+1)]
    exact mul_le_mul_of_nonneg_right (cap_mono hB he) (pow_nonneg (zero_le_one.trans hp) _)

#print axioms tower_bound
end Cyclic.Orders.Agreement.Multi
end
