import OrdersRadixResponseMass

/-! Choose one normalized readout before specifying a
high translation. The coefficient at each retained low pair
is the same for every high translation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
open Rebase (Low digit digit_cast digit_real shift)
open NearFour.Exact (center)
variable {p P : ℕ}
open Cube (pr)
open Sharp (eps)
variable {D : Low p → Prop} {β : Low p → ZMod P}
variable {Q : ZMod (P*p^2) → ℂ}
variable {η : ℝ}


theorem pair_hit (A : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p P : ℕ) [NeZero p] [NeZero P],
      ∀ (D : Low p → Prop) (β : Low p → ZMod P), (∀ z, D z → Narrow z) →
      Return.Product.Freiman (G:=fun _ : Fin 2 => ZMod p) D β → eps (A*n) ≤ pr D →
      ∃ Q : ZMod (P*p^2) → ℂ, Bdd Q ∧ Rebase.JointWitness K n p Q ∧
        eps (K*n+1) ≤ pr (hit D β Q (eps (K*n+1))) ∧
        ∀ (z : Low p) (u : ZMod P),
          (𝔼 v, sample Q z (v+u) * conj (chi (β z) v)) = response Q β z * chi (β z) u := by
  obtain ⟨K,hK,H⟩ := Rebase.joint_endpoint (16*A)
  refine ⟨K,hK,?_⟩
  intro n hn p P _ _ D β hD hb hd
  have ht := test_dyadic hD hb hd
  rw [← Nat.mul_assoc] at ht
  obtain ⟨Q,hQ,hc,hj⟩ := H n hn (P*p^2) _ (test_disk D β) ht
  exact ⟨Q,hQ,hj p,response_dyadic hQ hc,response_shift Q β⟩

#print axioms pair_hit

end Cyclic.Orders.Joint.Radix
end
