import OrdersFlagBoxDefs

/-! Output of the finite-mask step. One family of masks and one
frequency box serve the whole retained event. The phase parameters
are still averaged, so a common translation can be chosen later. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def MaskTheorem (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ, ∀ {p m : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {U : Fin m → ZMod p} {Z : ZMod p → Vec m} {y : X p r → Fin r → Vec m}
      {P : Form r m} {L : X p r → Vec m →ₗ[ℝ] ℝ} {E : X p r → Prop},
      Ordinary n U Z y P L E →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : I → Word r → ZMod p → ℂ)
        (k : ℕ) (V : Fin k → ZMod p) (S : Finset (ZMod p)) (F : X p r → Prop),
        (∀ i w, Bdd (Q i w)) ∧
        (∀ i w, Observation (r+1) C (C*n^r) (C*n) (Q i w)) ∧
        k ≤ C*n ∧ (∀ ν ∈ S, InBox V (C*n) ν) ∧ (∀ h, F h → E h) ∧
        eps (C*n) ≤ Cube.pr F ∧
        ∀ h, F h → eps (C*n) ≤ 𝔼 i : I,
          ∑ ν ∈ S, ‖hat (corner (Q i) h) (rounded U (L h) + ν)‖^4

#print MaskTheorem
end Cyclic.Orders.Flag
end
