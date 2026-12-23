import OrdersRadixTurnPacking

/-! The radix can be fixed before the final modulus.
Round the one packed turn at every sufficiently large
modulus while keeping all previous character requests. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}


lemma Approximates.perturb {x y u δ : ℝ} (h : Approximates ε x y) (he : |u-x| ≤ δ) :
    Approximates (δ+ε) u y := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  rw [show u-y-z = (u-x)+(x-y-z) by ring]
  exact (abs_add_le _ _).trans (add_le_add he hz)

theorem rounded_packing (hB : 0 < B) (hP : B^(m+1) ≤ P) (t : Fin m → ℝ) :
    ∃ a : ℤ, ∀ i : Fin m, Approximates (1/(B:ℝ)) ((B:ℝ)^i.val*((a:ℝ)/P)) (t i) := by
  obtain ⟨y,hy⟩ := turn_packing hB t
  have hp : 0 < P := (pow_pos hB _).trans_le hP
  refine ⟨round (P*y),fun i => ?_⟩
  have he : (B:ℝ)^i.val*(B:ℝ) ≤ P := by
    rw [← pow_succ]
    exact_mod_cast (Nat.pow_le_pow_right hB (Nat.succ_le_succ i.isLt.le)).trans hP
  have hε : |(B:ℝ)^i.val*((round (P*y):ℝ)/P) - (B:ℝ)^i.val*y| ≤ 1/(2*(B:ℝ)) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (B:ℝ)^i.val)]
    refine (mul_le_mul_of_nonneg_left (round_error hp y) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hh := (hy i).perturb hε
  rwa [show 1/(2*(B:ℝ))+1/(2*(B:ℝ)) = 1/(B:ℝ) by field_simp; ring] at hh

#print axioms Approximates.perturb
#print axioms rounded_packing

end Cyclic.Orders.Joint.Radix
end
