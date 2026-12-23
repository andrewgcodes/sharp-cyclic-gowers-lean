import OrdersRadixTurnChain

/-! Each true turn may be measured with absolute error.
The required precision depends on the radix and final tolerance,
with no further loss from the length of the chain. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {x y K S δ ε : ℝ} {m : ℕ}


lemma chord_triangle {a b c d : ℂ} (ha : ‖a-b‖ ≤ ε) (hb : ‖b-c‖ ≤ δ)
    (hc : ‖d-c‖ ≤ ε) : ‖a-d‖ ≤ 2*ε + δ := by
  rw [norm_sub_rev] at hc
  exact (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    ((add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans
      (add_le_add ha hb)) hc).trans_eq (by ring))

theorem recover_noisy (hK : 0 ≤ K) (hs : K*(2*ε+δ) ≤ 1/4) (hS : 0 < S)
    (hm : S ≤ K^m) (hx : |x| ≤ S/8) (hy : |y| ≤ S/8)
    (u v : ℕ → ℂ) (hu : ∀ i ≤ m, ‖e (K^i*(x/S)) - u i‖ ≤ ε)
    (hv : ∀ i ≤ m, ‖e (K^i*(y/S)) - v i‖ ≤ ε)
    (he : ∀ i ≤ m, ‖u i - v i‖ ≤ δ) : |x-y| ≤ 2*ε+δ :=
  recover_scale hK hs hS hm hx hy fun i hi =>
    chord_triangle (hu i hi) (he i hi) (hv i hi)

#print axioms chord_triangle
#print axioms recover_noisy

end Cyclic.Orders.Joint.Radix
end
