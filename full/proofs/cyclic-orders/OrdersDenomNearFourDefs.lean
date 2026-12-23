import OrdersNearFourDefs

/-! Integral digit columns made out of actual differences of the prescribed set. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open scoped Classical Pointwise
set_option autoImplicit false

def Anchors : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}, d ≤ A*n →
    ∀ T : H → Fin d → ℤ, (∀ x i, (T x i).natAbs ≤ 2^(A*n)) → Regular (A*n) T →
    ∀ S : Finset (Fin d → ℤ), S ⊆ Cube.values T → (Cube.values T).card ≤ 2^(A*n)*S.card →
    ∃ (r D : ℕ) (t : H → Fin d → ℤ) (z : H → Fin r → ℤ) (w : Fin r → Fin d → ℤ),
      r ≤ C*n ∧ 1 ≤ D ∧ D ≤ 2^(C*n) ∧ (Cube.values t).card ≤ 2^(C*n) ∧
      (∀ x i, (z x i).natAbs ≤ 2^(C*n)) ∧ Regular (C*n) z ∧
      (∀ i, ∃ m ≤ 2^(C*n), ∃ f : Fin m → Fin d → ℤ,
        (∀ j, f j ∈ S-S) ∧ w i = ∑ j, f j) ∧
      ∀ x, D • T x = D • t x + ∑ i, z x i • w i

def AnchorDigits : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {H : Type} [AddCommGroup H] [Fintype H] {r : ℕ}, r ≤ A*n →
    ∀ (W : Fin r → ℕ) (f : H → Fin r → ℤ), (∏ i, (1+W i)) ≤ 2^(A*n^2) →
    (∀ x i, (f x i).natAbs ≤ W i) → Regular (A*n) f →
    ∃ (s : ℕ) (i : Fin s → Fin r) (a : Fin s → ℕ) (z : H → Fin s → ℤ),
      s ≤ C*n ∧ (∀ j, a j ≤ 2^(C*n)*W (i j)) ∧
      (∀ x j, (z x j).natAbs ≤ 2^(C*n)) ∧ Regular (C*n) z ∧
      ∀ x, f x = ∑ j, z x j • (Pi.single (i j) (a j : ℤ) : Fin r → ℤ)

end Cyclic.Orders.NearFour
end
