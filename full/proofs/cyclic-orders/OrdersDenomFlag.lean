import OrdersDenomFlagPhase

/-! Diagonal symmetrization on measured edges. The input D can be any
set retained by measurement. The proper terms extend to all step tuples,
and the identity is required on the retained subset only. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Gowers
open NearFour (Regular Vec)
open NearFour.Exact (edge)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r m n : ℕ} [Fact (Nat.Prime p)] {Z : ZMod p → Vec m}

theorem freeze_phase_exact (hr : 0 < r) (hp : r < p) (hz : Regular n Z)
    (T : Tensor r m) (s a : X p r) (b : Fin (copiesDiag r) → ZMod p)
    {D : X p r → Prop} (hD : eps n ≤ Cube.pr D) :
    ∃ S : X p r → Prop, (∀ h, S h → D h) ∧ eps (phaseCost r*n) ≤ Cube.pr S ∧
      ∃ L : Fin r → X p r → Vec m →ₗ[ℝ] ℝ, Proper L ∧ ∀ h, S h →
        phase (fun v => T (fun i => edge Z (s i) (v i))) a b (commonSlope r) h =
          symTensor T (Z ∘ h) + ∑ i, L i h := by
  obtain ⟨S,hS,hρ,C,hC⟩ := Polar.freeze hp hz s a b hD
  exact ⟨S,hS,hρ,Polar.assemble hr Z T s a b _ C S hC⟩

theorem freeze_phase (hr : 2 ≤ r) (hp : r < p) (hz : Regular n Z)
    (T : Tensor r m) (s a : X p r) (b : Fin (copiesDiag r) → ZMod p)
    {D : X p r → Prop} (hD : eps n ≤ Cube.pr D) :
    ∃ S : X p r → Prop, (∀ h, S h → D h) ∧ eps (phaseCost r*n) ≤ Cube.pr S ∧
      ∃ T' : Tensor r m, (∀ z (σ : Equiv.Perm (Fin r)), T' (z ∘ σ) = T' z) ∧
      ∃ L : Fin r → X p r → Vec m →ₗ[ℝ] ℝ, Proper L ∧ ∀ h, S h →
        phase (fun v => T (fun i => edge Z (s i) (v i))) a b (commonSlope r) h =
          T' (Z ∘ h) + ∑ i, L i h := by
  obtain ⟨S,hS,hρ,he⟩ := freeze_phase_exact (by omega) hp hz T s a b hD
  exact ⟨S,hS,hρ,symTensor T,symTensor_symm T,he⟩

#print axioms symTensor_eval
#print axioms freeze_phase_exact
#print axioms freeze_phase
end Cyclic.Orders.Flag
end
