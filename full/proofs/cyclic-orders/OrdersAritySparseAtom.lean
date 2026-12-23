import OrdersArityPowerAtom

/-! Approximation need hold only on a sparse
subset of tuples and clock values. The selected power is
common to the whole domain, and only the original tuple
mask remains when averaging the coefficient. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {n j : ℕ} {z : ℂ}
variable {p : ℕ} [Fact (Nat.Prime p)] {Y : Type} [Fintype Y] [Nonempty Y]


variable (E : Y → Prop) (ξ : Y → ZMod p) (V : Y → ZMod p → ℂ)

omit [Nonempty Y] in
lemma masked_moment (hj : 1 ≤ j) (hp : j < p) :
    (𝔼 x, (discrepancyAt E ξ V x ^ j).re) =
      𝔼 h, if E h then (hat (powered j (V h)) (ξ h)).re else 0 := by
  have hj' : (j:ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt hj hp)
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun h _ => ?_
  by_cases hh : E h
  · simp only [discrepancyAt,if_pos hh]
    exact power_hat hj' _ _
  simp only [discrepancyAt,if_neg hh,zero_pow (by omega : j ≠ 0),Complex.zero_re,
    Fintype.expect_const]

theorem sparse_atom {ρ : ℝ} (hb : ∀ h, Bdd (V h))
    (hn : 0 < n) (hp : n < p) (hρ : 0 < ρ) (hlen : 8 ≤ ρ*n)
    (S : Y × ZMod p → Prop) (hs : ρ ≤ Cube.pr S)
    (hc : ∀ h t, S (h,t) → E h ∧ (n:ℝ)*‖V h t - chi (ξ h) t‖ ≤ 1/2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      ρ/16 ≤ 𝔼 h, if E h then (hat (powered j (V h)) (ξ h)).re else 0 := by
  have hZ (x) : ‖discrepancyAt E ξ V x‖ ≤ 1 := by
    rw [discrepancyAt]
    split
    · rw [norm_mul,Complex.norm_conj,norm_chi,mul_one]
      exact hb _ _
    simp
  obtain ⟨j,hj,hle,hu⟩ := sparse_power hZ hn hρ hlen S hs (by
    rintro ⟨h,t⟩ hh
    obtain ⟨he,hv⟩ := hc h t hh
    rw [discrepancy_error ξ V he]
    exact hv)
  exact ⟨j,hj,hle,hu.trans_eq (masked_moment E ξ V hj (hle.trans_lt hp))⟩

#print axioms masked_moment
#print axioms sparse_atom

end Cyclic.Orders.Joint.Arity
end
