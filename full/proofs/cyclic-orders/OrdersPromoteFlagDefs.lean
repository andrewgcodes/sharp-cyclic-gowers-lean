import OrdersFibreExactFourKernelDefs

/-! The fourth moment after removing a bounded fractional slope on
one fixed patch. All auxiliary parameters may be averaged jointly. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def FractionalFourth : Prop :=
  ∀ {p m n : ℕ} [NeZero p] {ι : Type} [Fintype ι] [Nonempty ι],
    2 ≤ n → m ≤ n → ∀ (U : Fin m → ZMod p) (c lam : NearFour.Vec m)
      (Γ : ZMod p) (Q Q' : Finset (ZMod p)) (F : ι → ZMod p → ℂ) (phase : ι → ℂ),
      (∀ i, ‖phase i‖ ≤ 1) → (∀ i, Bdd (F i)) →
      (∀ i x, F i x ≠ 0 → ∀ j, |center (U j*x)-c j| ≤ 1/16) →
      (∀ ν ∈ Q, ∀ ξ, InBox U (100*n) ξ → Γ+ν+ξ ∈ Q') →
      eps n ≤ 𝔼 i, ∑ ν ∈ Q, ‖hat (fun x => phase i * chi (-Γ) x *
        e (-(∑ j, (lam j - (round (lam j):ℝ))*center (U j*x))) * F i x) ν‖^4 →
      eps (100*n) ≤ 𝔼 i, ∑ ν ∈ Q', ‖hat (F i) ν‖^4

#print FractionalFourth
end Cyclic.Orders.Flag
end
