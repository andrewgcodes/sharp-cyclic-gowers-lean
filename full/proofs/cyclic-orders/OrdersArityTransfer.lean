import OrdersArityReadout

/-! The graph formulation and the real-signal
formulation have the same strength at each order. A single
fixed tall power scale suffices, with an arbitrary lower
cutoff absorbed into the constant. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


theorem SelectedTest.signal (h : SelectedTest d) : Signal d := by
  obtain ⟨C,hC,H⟩ := h
  have hk : 1 ≤ Spectrum.cost d := by unfold Spectrum.cost; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨C*(Spectrum.cost d)^(d+1),Nat.mul_pos hC (Nat.one_le_pow _ _ hk),fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H (Spectrum.cost d*n) (hn.trans (Nat.le_mul_of_pos_left n hk))
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  obtain ⟨E,ξ,he⟩ := select d (by omega : 1 ≤ n) hf hu
  exact (hP hp hf he).enlarge le_rfl

theorem Signal.selected (h : Signal d) : SelectedTest d := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hp f E ξ hf he
  exact hP hp hf he.input

theorem Scaled.signal (h : Scaled d b) (hb : 3 ≤ b) : Signal d := by
  obtain ⟨C,n₀,hC,H⟩ := h
  let K := (n₀+2)^b+2^b
  have hk : 1 ≤ K := by unfold K; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨C*K^(d+1),Nat.mul_pos hC (Nat.one_le_pow _ _ hk),fun n hn => ?_⟩
  obtain ⟨t,ht,ht₀,hlo,hhi⟩ := Response.power_scale b n₀ hb n hn
  obtain ⟨P,hP⟩ := H t ht ht₀
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  exact (hP hp hf ((eps_le hlo).trans hu)).enlarge hhi

theorem fifth_iff : Signal 2 ↔ TripleTest := by
  constructor
  · intro h
    obtain ⟨C,hC,H⟩ := h.selected
    refine ⟨C,hC,fun n hn => ?_⟩
    obtain ⟨P,hP⟩ := H n hn
    refine ⟨P,?_⟩
    intro p _ hp f E ξ hf he
    exact hP hp hf (selected_two.mpr he)
  intro h
  apply SelectedTest.signal
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H n hn
  refine ⟨P,?_⟩
  intro p _ hp f E ξ hf he
  exact hP hp hf (selected_two.mp he)

#print axioms SelectedTest.signal
#print axioms Signal.selected
#print axioms Scaled.signal
#print axioms fifth_iff

end Cyclic.Orders.Joint.Arity
end
