import OrdersFlagBoxDefs

/-! The mask, its translate, and the terminal corner have been chosen.
The enlarged integral frequency box is common to all step tuples. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
open NearFour

def ChosenCorner (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p → d ≤ A*t^(2*r) →
    ∀ {f : ZMod p → ℂ} {U : Fin m → ZMod p} {Z : ZMod p → Vec m}
      {y : X p r → Fin r → Vec m} {P : Form r m}
      {L : X p r → Vec m →ₗ[ℝ] ℝ} {E : X p r → Prop}
      {ξ : X p r → ZMod p} {V : Fin d → ZMod p},
      Bdd f → Ordinary (A*t^2) U Z y P L E →
      (∀ h, E h → eps (A*t^2) ≤ ‖hat (der f h) (ξ h)‖ ∧
        InBox V (A*t^2) (ξ h - rounded U (L h))) →
      ∃ (q : ZMod p → ℂ) (k : ℕ) (W : Fin k → ZMod p),
        Bdd q ∧ Observation (r+1) C (C*t^(2*r)) (C*t^2) q ∧ k ≤ C*t^(2*r) ∧
        eps (C*t^2) ≤ 𝔼 h : X p r,
          ∑ ν ∈ univ.filter (InBox W (C*t^2)), ‖hat (der (fun x => f x * conj (q x)) h) ν‖^4

#print ChosenCorner
end Cyclic.Orders.Flag
end
