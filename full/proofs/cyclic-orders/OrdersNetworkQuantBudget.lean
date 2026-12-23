import OrdersNetworkQuantCost
import OrdersLayersQuant

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

theorem prepare (r : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ G : Model d, G.step = r →
      G.ChartBound ((2:ℝ)^B) →
      dim (clock G) ≤ B^c ∧ ∃ M : ℝ, 2 ≤ M ∧ (2:ℝ)^B ≤ M ∧
        M ≤ (2:ℝ)^(B^c) ∧ cost G M ≤ (2:ℝ)^(B^c) ∧ (group (clock G)).ChartBound M ∧
        ∀ u, ‖u‖ ≤ 1 → ‖(raw (clock G)).encode u‖ ≤ M * ‖u‖ := by
  obtain ⟨v,hv,ht⟩ := Raw.chart_encode_of_unit (r+1) (by omega)
  let u := max (2*(r+1)+1) (2+unitExponent (r+1))
  let c := u*v + finalExponent r
  have hu : 2 ≤ u := by unfold u; omega
  have hu' : u ≤ u*v := Nat.le_mul_of_pos_right _ hv
  have he : u*v ≤ c := Nat.le_add_right _ _
  refine ⟨c,by omega,?_⟩
  intro d B hB hd G hk hg
  have h₁ : 1 ≤ B := by omega
  have hinit := cap_eight hB
  have hd' := cap_basic hB hd
  have hb : (2:ℝ)^B ≤ cap B 2 := pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide) _)
  have hl := clock_bound G (hg.mono hb) (by linarith)
  have hdim : dim (clock G) ≤ B^u := by
    apply (dim_clock G hB hd).trans
    rw [hk]
    exact Nat.pow_le_pow_right h₁ (le_max_left _ _)
  have hc : unitCost (clock G) (cap B 2) ≤ cap B u := by
    apply (unit_le _ hinit (by push_cast; linarith)).trans
    have hl' : (clock G).step = r+1 := congrArg Nat.succ hk
    rw [hl']
    exact (absorb hB _ _).trans (cap_mono hB (le_max_right _ _))
  have huB : 2 ≤ B^u := hB.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨hchart,henc⟩ := ht huB hdim (raw (clock G)) (congrArg Nat.succ hk)
    (fun x y hx hy => (raw_unit _ hl x y hx hy).trans hc)
  rw [← pow_mul] at hchart henc
  have hh := cap_mono hB (show 2 ≤ u*v by omega)
  refine ⟨hdim.trans (Nat.pow_le_pow_right h₁ (hu'.trans he)),cap B (u*v),
    (by norm_num : (2:ℝ) ≤ 8).trans (hinit.trans hh),hb.trans hh,cap_mono hB he,?_,hchart,henc⟩
  apply (cost_le G (hinit.trans hh) (hd'.trans hh)).trans
  rw [hk]
  exact absorb hB _ _

#print axioms prepare

end Cyclic.Orders.Nil.Quant
end
