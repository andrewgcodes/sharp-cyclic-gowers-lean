import OrdersPoolTorsion
import OrdersGeneratorBox
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The small sumset also gives a short generating list in
prime torsion. Division uses only an integer below the prime. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G]
open Denom.Exact (IBox ev)
open NearFour.Exact (sums sums_iff)
variable {p d k : ℕ} [Fact (Nat.Prime p)]

theorem height (j : ℕ) : Real.exp (j:ℝ) ≤ ((2:ℝ)^2)^j := by
  rw [← mul_one (j:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.exp_one_lt_three.le.trans (by norm_num)) _

theorem short (hp : (2^k)^2 < p) (hk : 2 ≤ k)
    (hn : ∀ x : G, p • x = 0) (hd : d+1 ≤ (2^k)^3)
    (S T : Finset G) (hs : 0 ∈ S) (ht : ∀ x, Inside S ((2^k)^5) x → x ∈ T)
    (hc : T.card ≤ (2^k)^d) :
    ∃ m ≤ d, ∃ U : Fin m → G, ∀ x ∈ S, IBox (8*k) U x := by
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hn
  have h₀ : 0 ∈ (S : Set G) := hs
  have h₁ : sums ((2^k)^5) (S : Set G) ⊆ T := by
    intro x hx
    obtain ⟨f,hf,hx⟩ := (sums_iff x).mp hx
    exact ht _ ⟨_,f,fun _ => 1,hf,by simp,by simpa using hx.symm⟩
  obtain ⟨m,hm,U,D,hD,hD',_,h⟩ :=
    Short.generators (Nat.pow_le_pow_right (by decide : 0 < 2) hk) h₀ hd T h₁ hc
  have hne : (D:ZMod p) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hD'.trans_lt hp),ZMod.val_zero] at this
    omega
  refine ⟨m,hm,fun i => (D:ZMod p)⁻¹ • U i,fun x hx => ?_⟩
  obtain ⟨z,hz,he⟩ := h x hx
  refine ⟨z,?_,?_⟩
  · rw [Nat.mul_comm 8 k,pow_mul]
    exact hz
  rw [NearFour.Anchor.read_apply] at he
  rw [ev]
  simp_rw [smul_comm (z _) ((D:ZMod p)⁻¹),← smul_sum,← he,
    ← Nat.cast_smul_eq_nsmul (ZMod p),inv_smul_smul₀ hne]

#print axioms short
end Cyclic.Orders.Joint.Pool
end
