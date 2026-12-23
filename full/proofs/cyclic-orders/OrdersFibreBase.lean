import OrdersFibreInverse

/-! The order-two case has no sparse input, and the same dyadic prime
interface holds with a single degree-one character. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
open scoped ComplexConjugate
set_option autoImplicit false

theorem prime_two (k : ℕ) (hk : 1 ≤ k) : Prime 2 (@Test k) := by
  refine ⟨2,by decide,fun n hn => ⟨0,?_⟩⟩
  intro p _ _ f hf hu
  obtain ⟨a,ha⟩ := U2_correlation hf
  refine ⟨_,(character hk a).conj.mono (by nlinarith),fun x => by simp,?_⟩
  rw [← bit_pow]
  exact (pow_le_pow_left₀ (bit_pos n).le hu 2).trans ha

#check prime_two
#print axioms prime_two
end Cyclic.Orders.Fibre
end
