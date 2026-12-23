import OrdersLowerExactFourPromote
import OrdersLowerExactFourUniform
import OrdersLowerExactFourRates

/-! Fix a common positive denominator for the two edges and every
small third displacement. The last loss of density is at most the
size of the denominator list and is independent of accuracy. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Gowers
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {Z : ZMod p → Vec m} {T : Tri m} {s₁ s₂ : ZMod p}
  {f : ZMod p → ℝ} {E : ZMod p × ZMod p → Prop}

def Uniform (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (T : Tri m)
    (Z : ZMod p → Vec m) (s₁ s₂ : ZMod p) (n d : ℕ) (h : ZMod p × ZMod p) (q : ℕ) :=
  ∀ z, z = edge Z s₁ h.1 ∨ z = edge Z s₂ h.2 ∨ smallActive γ χ (eps (width n+width n)) z →
    SkewAt γ χ T q (eps (width n + accuracy n d + width n)) (eps (width n+width n)) (eps d) z

lemma on_edge (hn : 2 ≤ n) (hf : Glue.unit f) (hr : r ≤ n^2)
    (hh : Packet n f γ χ Z T s₁ s₂ E) (d : ℕ) (h : ZMod p × ZMod p) (he : trim n E h) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(16*width n) ∧ Uniform γ χ T Z s₁ s₂ n d h q := by
  have hx := edge_trial (swap_packet hh) hf hr he.2.1 (accuracy n d)
  have hy := edge_trial hh hf hr he.2.2 (accuracy n d)
  have hz := full_trial hn hh hf hr (accuracy n d)
  have hw := (width_lower n).2.2
  obtain ⟨q,hq,hb,hall⟩ := fixed_q (γ := γ) (χ := χ) (T := T)
    (by positivity : 0 < 2^width n) (accuracy_ok n d)
    (eps_pos _).le (eps_lt_half (by omega : 2 ≤ width n + accuracy n d))
    (eps_pos _).le (eps_lt_half hw) hx hy hz
  rw [← pow_mul,Nat.mul_comm (width n) 16] at hb
  simp only [eps_div] at hall
  exact ⟨q,hq,hb,fun z h => weaken (hall z h) le_rfl le_rfl (accuracy_bound hb)⟩

theorem freeze (hn : 2 ≤ n) (hf : Glue.unit f) (hr : r ≤ n^2)
    (hh : Packet n f γ χ Z T s₁ s₂ E) (d : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(16*width n) ∧ ∃ E' : ZMod p × ZMod p → Prop,
      (∀ h, E' h → E h) ∧ eps (n+1+16*width n) ≤ pr E' ∧
      ∀ h, E' h → Uniform γ χ T Z s₁ s₂ n d h q := by
  obtain ⟨q,hq,hb,E',hE',hpos,hall⟩ := freeze_nat (trim_mass hh.popular)
    (Uniform γ χ T Z s₁ s₂ n d) (on_edge hn hf hr hh d)
  exact ⟨q,hq,hb,E',fun h h' => (hE' h h').1,hpos,hall⟩

#print axioms on_edge
#print axioms freeze
end Cyclic.Orders.NearFour.Exact.HallProof
end
