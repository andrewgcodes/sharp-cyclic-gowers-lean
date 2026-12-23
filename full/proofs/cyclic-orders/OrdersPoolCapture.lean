import OrdersPoolAdd

/-! A bounded number of entropy bits controls a whole signed
sumset, provided the number of available convolution powers
dominates the square of its length times the entropy. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]

def Inside (S : Finset G) (N : ℕ) (v : G) :=
  ∃ (k : ℕ) (f : Fin k → G) (c : Fin k → ℤ),
    (∀ i, f i ∈ S) ∧ (∑ i, (c i).natAbs) ≤ N ∧ v = ∑ i, c i • f i

theorem capture (S : Finset G) (Z : Law G) {m N : ℕ} {J : ℝ}
    (hJ : 0 < J) (hN : 1 ≤ N)
    (h : 324*J*(N:ℝ)^2 < (m:ℝ))
    (hH : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → (convPow Z j).H ≤ J)
    (hs : ∀ v ∈ S, variation Z v ≤ 1/3) :
    ∃ T : Finset G, (T.card:ℝ) ≤ Real.exp (8*J) ∧ ∀ v, Inside S N v → v ∈ T := by
  let ε : ℝ := 1/((3:ℝ)*(N:ℝ))
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 36*J < m*ε^2 := by
    unfold ε
    rw [div_pow,one_pow,mul_one_div,lt_div_iff₀ (by positivity)]
    exact (show 36*J*((3:ℝ)*N)^2 = 324*J*(N:ℝ)^2 by ring).trans_lt h
  obtain ⟨Y,hY,hy⟩ := power Z hH (show 0 ≤ ε by unfold ε; positivity) hc
  refine ⟨atoms Y J-atoms Y J,?_,?_⟩
  · apply (Nat.cast_le.mpr card_sub_le).trans
    rw [Nat.cast_mul,show 8*J=4*J+4*J by ring,Real.exp_add]
    exact mul_le_mul (atoms_card ..) (atoms_card ..) (by positivity) (by positivity)
  rintro v ⟨k,f,c,hf,hc',rfl⟩
  apply all_sums f c hJ hY (fun i => hy _ (hs _ (hf i)))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (by unfold ε; positivity : 0 ≤ ε)).trans
  unfold ε
  exact le_of_eq (by field_simp)

#print axioms capture
end Cyclic.Orders.Joint.Pool
end
