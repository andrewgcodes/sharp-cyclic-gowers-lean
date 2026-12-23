import OrdersNearDefs
import OrdersControlPaley
import OrdersControlMoment

/-!
# Large norm in one vertex of a whitened cube

The scalar fourth moments give the square of the rank as a vector
fourth moment. A vertex with at least the average trace then has a
fixed positive probability of contributing half that trace.
-/
noncomputable section
namespace Cyclic.Orders.Near
open Finset
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {d R : ℕ} {Ω : Type} [Fintype Ω]

def direction (x : WhiteSpace R) : WhiteSpace R := ‖x‖⁻¹ • x

lemma direction_unit {x : WhiteSpace R} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma direction_eval (x : WhiteSpace R) : |⟪direction x,x⟫| = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [direction,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx),abs_of_nonneg (norm_nonneg _)]

lemma fixed_slot (ν : Law Ω) (Z : Word d → Ω → WhiteSpace R)
    (ht : (𝔼 i, ν.avg (fun ω => ‖Z i ω‖^2)) = (R:ℝ)) :
    ∃ i, (R:ℝ) ≤ ν.avg (fun ω => ‖Z i ω‖^2) := by
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect univ_nonempty ht.ge
  exact ⟨i,hi⟩

theorem large_vertex (ν : Law Ω) (Z : Word d → Ω → WhiteSpace R) {K : ℝ}
    (hK : 0 < K) (hR : 0 < R)
    (ht : (𝔼 i, ν.avg (fun ω => ‖Z i ω‖^2)) = (R:ℝ))
    (hm : ∀ v, ‖v‖ = 1 → ∀ i, ν.avg (fun ω => ⟪v,Z i ω⟫^4) ≤ K) :
    ∃ i, 1 / (4*K) ≤ ν.probability (fun ω => (R:ℝ)/2 ≤ ‖Z i ω‖^2) := by
  obtain ⟨i,hi⟩ := fixed_slot ν Z ht
  have hf := Geometric.norm_fourth ν (Z i) (fun v hv => hm v hv i)
  have hp := Geometric.paley ν (fun ω => ‖Z i ω‖^2) ((R:ℝ)/2) (by positivity) (by linarith)
  simp only [← pow_mul,show 2*2 = (4:ℕ) from rfl] at hp
  have hh := hp.trans (mul_le_mul_of_nonneg_left hf (Geometric.probability_nn ν _))
  refine ⟨i,(div_le_iff₀ (show 0 < 4*K by positivity)).mpr ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (R:ℝ)^2 by positivity)
  linarith only [hh]

#print axioms large_vertex
end Cyclic.Orders.Near
