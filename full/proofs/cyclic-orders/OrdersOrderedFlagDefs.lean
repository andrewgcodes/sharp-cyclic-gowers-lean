import OrdersControlExactFourTaper
import OrdersFibreExactFourKernelDefs

noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m k n r b a c : ℕ}

structure Predictor [NeZero p] (n : ℕ) (u : ZMod p → Sharp.Z m) (γ : Fin k → ZMod p)
    (V : Finset (Sharp.Z m)) (ρ : ZMod p → Sharp.Z m → ℝ) (w : ZMod p → ℝ)
    (D : Finset (Sharp.Z m)) : Prop where
  size : k ≤ n
  bound : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ 2^n
  nn : ∀ x v, 0 ≤ ρ x v
  mass : ∀ x, ∑ v ∈ V, ρ x v = 1
  support : ∀ x v, v ∉ V → ρ x v = 0
  lip : ∀ x y δ, 0 ≤ δ → Bohr γ δ (y-x) → ∑ v ∈ V, |ρ y v - ρ x v| ≤ (2:ℝ)^n * δ
  regular : Regular n u
  pos : ∀ x, 0 ≤ w x
  mean : (𝔼 x, w x) = 1
  fourier : ∀ ξ, (𝔼 x, (w x:ℂ) * Gowers.chi ξ x) ≠ 0 → InBox γ n ξ
  small : D.card ≤ 2^n
  frequent : eps n ≤ 𝔼 x, if u x ∈ D then w x else 0

def DigitPredict (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
    ∀ {m : ℕ} (Z : ZMod p → Vec m) (U : Fin m → ZMod p) (T : Finset (Sharp.Z m)),
      Lifts n Z → (∀ x, Nil.integral (Z x - CenterGuard.tuple U x)) →
      T.card ≤ 2^n → (∀ v ∈ T, ∀ i, (v i).natAbs ≤ 2^n) →
      ∃ (u : ZMod p → Sharp.Z m) (k : ℕ) (γ : Fin k → ZMod p) (V : Finset (Sharp.Z m))
        (ρ : ZMod p → Sharp.Z m → ℝ) (w : ZMod p → ℝ) (D : Finset (Sharp.Z m)),
        Predictor (C*n) u γ V ρ w D ∧
        (∀ x i, (u x i:ℝ) = Z x i - CenterGuard.tuple U x i) ∧
        ∀ (h : Fin r → ZMod p) (x : ZMod p) (y : Fin r → Vec m),
          (∀ i, ∃ v ∈ T, ∀ j, y i j = Z (h i) j + (v j:ℝ)) →
          ∀ (ω : Finset (Fin r)) (v : Sharp.Z m),
          (∀ j, CenterGuard.tuple U (Gowers.vertex h x ω) j + (v j:ℝ) = Z x j + ∑ i ∈ ω, y i j) →
          v ∈ V ∧ eps (C*n) ≤ ρ (Gowers.vertex h x ω) v

namespace Predictor
variable [NeZero p] {u : ZMod p → Sharp.Z m} {γ : Fin k → ZMod p} {V : Finset (Sharp.Z m)}
    {ρ : ZMod p → Sharp.Z m → ℝ} {w : ZMod p → ℝ} {D : Finset (Sharp.Z m)}

theorem mass_subtype (h : Predictor n u γ V ρ w D) (x : ZMod p) :
    ∑ v : V, ρ x v = 1 := by rw [Finset.sum_coe_sort]; exact h.mass x

theorem lip_subtype (h : Predictor n u γ V ρ w D) (x y : ZMod p)
    (δ : ℝ) (hd : 0 ≤ δ) (hb : Bohr γ δ (y-x)) :
    ∑ v : V, |ρ y v - ρ x v| ≤ (2:ℝ)^n * δ := by
  exact (Finset.sum_coe_sort V (fun v => |ρ y v - ρ x v|)).le.trans (h.lip x y δ hd hb)

end Predictor
#print DigitPredict
end Cyclic.Orders.Flag
end
