import OrdersSeedComplex

/-! Round up to the next eighth power and remove the
auxiliary parameter. The bit loss remains linear and the
quadratic width remains at most a constant times n squared. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


theorem prime_charts (A : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℂ},
      Bdd f → eps (A*n) ≤ U 4 f →
      ∃ g, Signed (C*n^2) (C*n) g ∧ Bdd g ∧ eps (C*n) ≤ corr f g := by
  obtain ⟨C,hC,H⟩ := complex_charts A
  refine ⟨C*(2^8)^2,by omega,fun n hn => ?_⟩
  obtain ⟨t,ht,hle,hhi⟩ := NearFour.Parameter.round_up (by decide : 1 ≤ 8) hn
  obtain ⟨P,hP⟩ := H t ht
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  obtain ⟨g,hg,hc⟩ := hP hp hf ((eps_le (Nat.mul_le_mul_left A hle)).trans hu)
  have hdim : C*(t^8)^2 ≤ C*(2^8)^2*n^2 := by
    rw [mul_assoc C,← mul_pow]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left hhi 2)
  have hbits : C*t^8 ≤ C*(2^8)^2*n := by
    rw [mul_assoc C]
    exact Nat.mul_le_mul_left C (hhi.trans (Nat.mul_le_mul_right n (by decide)))
  exact ⟨g,hg.enlarge hdim hbits,hg.bounded,(eps_le hbits).trans hc⟩

#print axioms prime_charts

end Cyclic.Orders.Joint.Seed
end
