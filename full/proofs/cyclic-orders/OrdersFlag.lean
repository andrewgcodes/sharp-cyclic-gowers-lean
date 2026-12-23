import OrdersFlagAssembly
import OrdersRectFlag
import OrdersDropFlagGraph
import Mathlib.Data.Nat.Sqrt

/-! Conditional single-graph restart. The input is local comparison
to the true frequencies on a popular family, with arbitrary proper
terms. The conclusion is an ordinary Gowers norm of the original
signal times a single test. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

theorem ordinary_restart (r : ℕ) (hr : 2 ≤ r) : OrdinaryRestart r :=
  ordinary_restart_of_corner (chosen_corner r hr (masks r hr))

theorem single_graph (r : ℕ) (hr : 2 ≤ r) : SingleGraph r :=
  single_graph_of_restart hr (ordinary_restart r hr)

/-- Integer bit scale. The squared width condition includes odd
powers of L without rounding the exponent up to an integer. -/
def LogRestart (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p → d^2 ≤ A^2*L^(r+1) →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
      {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ},
      Bdd f → ((∃ E ξ, Graph (A*L) f γ χ Z T b E ξ) ∨ MassGraph (A*L) f γ χ Z T b) →
      ∃ Q : ZMod p → ℂ, Bdd Q ∧ GlobalObservation (r+1) C (C*L^r) (C*L) Q ∧
        eps (C*L) ≤ U (r+1) (fun x => f x * Q x)

theorem log_restart (r : ℕ) (hr : 2 ≤ r) : LogRestart r := by
  intro A ha
  let B := 5*A+1
  obtain ⟨J,hJ,H⟩ := single_graph r hr B (by unfold B; omega)
  let C := J + J*4^r + 4*J + 2
  refine ⟨C,by unfold C; omega,fun L hL => ?_⟩
  let t := L.sqrt + 1
  have ht : 2 ≤ t := Nat.succ_le_succ (Nat.sqrt_pos.mpr hL)
  have hlo : L < t^2 := Nat.lt_succ_sqrt' L
  have hhi : t^2 ≤ 4*L := by
    unfold t
    nlinarith [Nat.sqrt_le' L,Nat.sqrt_le_self L]
  obtain ⟨R,hR⟩ := H t ht
  refine ⟨R,?_⟩
  intro p m d _ hp hd f γ χ Z T b hf hg
  have hsize : d ≤ B*t^(r+1) := by
    have hd₂ : d^2 ≤ (B*t^(r+1))^2 := by
      rw [mul_pow,← pow_mul,Nat.mul_comm (r+1) 2,pow_mul]
      exact hd.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold B; omega) _)
        (Nat.pow_le_pow_left hlo.le _))
    exact le_of_not_gt fun h => (not_lt_of_ge hd₂) (Nat.pow_lt_pow_left h (by decide))
  have hinput : ∃ E ξ, Graph (B*t^2) f γ χ Z T b E ξ := by
    rcases hg with ⟨E,ξ,hg⟩ | hg
    · apply hg.massGraph.extract hf
      have h := Nat.mul_le_mul_left B hlo.le
      unfold B at *
      rw [add_mul,one_mul,Nat.mul_assoc] at h
      omega
    · apply hg.extract hf
      apply le_trans _ (Nat.mul_le_mul_left B hlo.le)
      unfold B
      rw [add_mul,one_mul,Nat.mul_assoc]
      omega
  obtain ⟨E,ξ,hg⟩ := hinput
  obtain ⟨Q,hQ,hobs,hu⟩ := hR hp hsize hf hg
  have hn : J*t^2 + 2 ≤ C*L := by
    have h := Nat.mul_le_mul_left J hhi
    rw [← Nat.mul_assoc, Nat.mul_comm J 4] at h
    unfold C
    rw [add_mul,add_mul]
    omega
  have hw : J*t^(2*r) ≤ C*L^r := by
    rw [pow_mul]
    apply (Nat.mul_le_mul_left J (Nat.pow_le_pow_left hhi r)).trans
    rw [mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  refine ⟨Q,hQ,?_,(eps_le (by omega : J*t^2 ≤ C*L)).trans hu⟩
  have ho := hobs.mono (by unfold C; omega : J ≤ C) hw
    (by omega : J*t^2 ≤ C*L-2)
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ C*L)] using global_observation hQ ho

#print axioms ordinary_restart
#print axioms single_graph
#print axioms log_restart
end Cyclic.Orders.Flag
end
