import OrdersControlExactFourTaper

/-! Cutoffs for one centered patch. A wrap costs the whole cutoff
amplitude at the starting point, even at an actual chart boundary. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p m r : ℕ}

structure Patch [NeZero p] (U : Fin m → ZMod p) (B : ℝ) (j : ZMod p → ℝ) : Prop where
  nn : ∀ x, 0 ≤ j x
  le : ∀ x, j x ≤ 1
  localize : ∃ c : Vec m, ∀ x, j x ≠ 0 → ∀ i, |CenterGuard.tuple U x i - c i| ≤ 1/16
  stable : Stable B (CenterGuard.tuple U) (fun x => (j x:ℂ))

def Patches (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {m : ℕ}, m ≤ n → ∀ (U : Fin m → ZMod p) (E : (Fin r → ZMod p) → Prop)
      (y : (Fin r → ZMod p) → Fin r → Vec m),
      eps n ≤ Cube.pr E →
      (∀ h, E h → ∀ i, Nil.integral (y h i - CenterGuard.tuple U (h i))) →
      (∀ h, E h → ∀ i, ‖y h i‖ ≤ (2:ℝ)^n) →
      ∃ (j : Word r → ZMod p → ℝ) (F : (Fin r → ZMod p) → Prop),
        (∀ w, Patch U ((2:ℝ)^(C*n)) (j w)) ∧ (∀ h, F h → E h) ∧ eps (C*n) ≤ Cube.pr F ∧
        ∀ h, F h →
          eps (C*n) ≤ Cube.pr (fun x => ∀ w, j w (Gowers.vertex h x w) = 1) ∧
          ∃ D : Word r → Sharp.Z m, D ∅ = 0 ∧ (∀ w i, (D w i).natAbs ≤ 2^(C*n)) ∧
            ∀ x, (∀ w, j w (Gowers.vertex h x w) ≠ 0) → ∀ w i,
              (D w i:ℝ) = CenterGuard.tuple U x i + (∑ l ∈ w, y h l i) -
                CenterGuard.tuple U (Gowers.vertex h x w) i

end Cyclic.Orders.Flag
end
