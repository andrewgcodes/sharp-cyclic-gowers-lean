import OrdersRadixMeasuredMode

/-! Retain the actual low pairs with measurable high
coefficients. Each retained pair comes with a single coefficient
and the same decoder for all high shifts. -/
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
open Rebase (ClockTriple word visit)
open Nil (Vec Model)
variable {d n K : ℕ} {G : Model d} {a b c : Vec d}


def Measured (K n : ℕ) [NeZero p] [NeZero P] (D : Low p → Prop) (β : Low p → ZMod P)
    (T : Low p → Prop) (W : Low p → ZMod P → ℂ) (A : Low p → ℂ) : Prop :=
  Mode P p K n W ∧ Bdd A ∧ eps (K*n+1) ≤ pr T ∧
    ∀ z, T z → D z ∧ eps (K*n+1) ≤ ‖A z‖ ∧
      ∀ u : ZMod P, (𝔼 v, W z (v+u) * conj (chi (β z) v)) = A z * chi (β z) u

theorem measure_pair (a : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (p P : ℕ) [NeZero p] [NeZero P],
      ∀ (D : Low p → Prop) (β : Low p → ZMod P), (∀ z, D z → Narrow z) →
      Return.Product.Freiman (G:=fun _ : Fin 2 => ZMod p) D β → eps (a*n) ≤ pr D →
      ∃ T W A, Measured K n D β T W A := by
  obtain ⟨K,hK,H⟩ := pair_hit a
  refine ⟨K,hK,?_⟩
  intro n hn p P _ _ D β hd hb hD
  obtain ⟨Q,hQ,hj,hm,hf⟩ := H n hn p P D β hd hb hD
  obtain ⟨W,hW,he⟩ := sample_mode hj
  refine ⟨hit D β Q (eps (K*n+1)),W,response Q β,hW,response_bound hQ β,hm,?_⟩
  intro z hz
  refine ⟨hz.1,hz.2,?_⟩
  intro u
  simp_rw [he z (hd z hz.1)]
  exact hf z u

#print axioms measure_pair

end Cyclic.Orders.Joint.Radix
end
