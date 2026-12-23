import GowersReadout
import GowersRemove
import GowersPrimeDefs

/-! The gluing proposition with the geometric inputs exposed. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable {K : ℝ} {C n : ℕ} {D : DistFn p (d+1) → Prop}

def readoutLip (J L τ : ℝ) := 3 * (J*L + 2*L/τ)

theorem glue (h : Setup p d D K C J L) (hm : 0 < m)
    (hw : 4 / (regularizer K C J ^ 2 * count m) ≤ (rate K (errorExp C)/3)^2)
    {R : (X p (d+1) → ℝ) → Prop} (hr : Realizes D m (readoutLip J L (regularizer K C J)) R)
    {f : ZMod p → ℝ} (hf : unit f) (hs : rate K 1 ≤ energy (S (d := d+1) f)) :
    ∃ B, R B ∧ unit B ∧ rate K (outExp C) ≤ ip (S f) B := by
  obtain ⟨U,ξ,P,G,hP,hG,hc⟩ := h.positive hf hs
  let τ := regularizer K C J
  let γ := rate K (errorExp C)
  have hγ : 0 < γ := rate_pos h.base _
  have hk : d + 1 ≤ 3 := by have := h.high; omega
  obtain ⟨Y,he⟩ := approx_fixed P h.tau hm
    (show 0 ≤ γ/3 by positivity) hw hG
  let B₀ := approx P τ Y (List.finRange (d+1)) G
  let V := chain P τ (List.finRange (d+1)) G
  have hB : unit B₀ := approx_unit P h.tau _ _ hG
  have herr : err V B₀ ≤ γ^2 := by
    have heq : err V B₀ = err B₀ V := by simp only [err,energy,sub_sq_comm]
    rw [heq]
    apply he.trans
    apply pow_le_pow_left₀ (by positivity)
    have hi : ((d+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast hk
    nlinarith only [mul_le_mul_of_nonneg_right hi hγ.le]
  have hi := ip_error (selected_unit 0 hf U ξ) herr hγ.le
  have hl : rate K (pairExp C) / 2 ≤ ip (selected 0 f U ξ) B₀ := by
    change rate K (pairExp C) - 2*γ ≤ ip _ V at hc
    have ht : γ ≤ rate K (pairExp C) / 8 := error_rate h.base C
    linarith only [hc,hi,ht,hγ]
  obtain ⟨u,hu⟩ := remove_selector hf 0 U ξ B₀
  refine ⟨_, hr (fun i => (P i).ρ) Y B₀ u (fun i => (hP i).dist) hB
    (array_lip hP Y hm hk h.tau h.count h.lip hG), remove_unit hB _ _, ?_⟩
  exact (out_rate h.base C).trans ((pow_le_pow_left₀ (half_pos (rate_pos h.base _)).le hl 2).trans hu)

#print axioms glue
end Cyclic.Gowers.Glue
