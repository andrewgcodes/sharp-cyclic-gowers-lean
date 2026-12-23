import U3ControlDecoder

/-!
# Changing the period of a product of Heisenberg orbits

The source generator is entirely unrestricted. A product with d blocks
becomes a product with 2d+1 blocks. The Lipschitz cost is at most the
cutoff constant plus nine times the original cost.
-/
noncomputable section
namespace Cyclic.U3.Period
set_option autoImplicit false
variable {N d : ℕ} [NeZero N] {B L : ℝ} {F : H d → ℂ} {ρ : ℝ → ℝ}

theorem change_period (g : H d) (hF : H.Decoder 1 L F) (hL : 0 ≤ L) (hρ : Window B ρ) :
    Test (2*d+1) (B+L*9) (fun x : ZMod N => (ρ (x.val / (N:ℝ)) : ℂ) * F (g.orbit x)) := by
  obtain ⟨p,l,q,hp,he⟩ := round_flow (speed N g)
  refine ⟨d+(d+1),by omega,_,
    (flow_linear N hp).append (flow_linear N (clocks_int l)),_,decode_decoder hF hL hρ q,?_⟩
  intro x
  rw [decode,H.orbit,H.append_pow,H.left_append,H.right_append,flow_pow,flow_pow,mul_one_div]
  rw [observe,gate_const _ ρ (clocks_s l _) (clock_time x),he _ (clock_time x),speed_val]

#print axioms change_period
end Cyclic.U3.Period
