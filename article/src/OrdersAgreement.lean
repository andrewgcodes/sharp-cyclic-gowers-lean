import OrdersNormalize
import OrdersGowersNormalize
import OrdersFibreFromAgreement
import OrdersApexQualitative

/-! The sparse real agreement input suffices for two estimates.
One normalizes the readout. The other controls the exponent of
the dimension sharply. The two readouts may differ. -/
namespace Cyclic.Orders
set_option autoImplicit false

theorem normalized_of_agreement {s : ℕ} (hs : 2 ≤ s)
    (ha : 3 ≤ s → Fibre.Agreement (s-2)) : Goal.Normalized s := by
  rcases Nat.eq_or_lt_of_le hs with h|h
  · subst s
    exact ⟨0, Goal.combined_two⟩
  obtain ⟨r,rfl⟩ : ∃ r, s = r+2 := ⟨s-2,by omega⟩
  exact normalized_of_prime (r := r) (by omega)
    (Fibre.from_agreement r (by omega) (ha h)) (Nil.normalize _)

theorem normalized_and_sharp {s : ℕ} (hs : 2 ≤ s)
    (ha : 3 ≤ s → Fibre.Agreement (s-2)) :
    Goal.Normalized s ∧ Goal.SharpDimension s := by
  have hn := normalized_of_agreement hs ha
  exact ⟨hn,sharp_dimension_of_normalized hs hn⟩

#print axioms Nil.normalize
#print axioms normalized_of_agreement
#print axioms normalized_and_sharp
end Cyclic.Orders
