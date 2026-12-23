import OrdersDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The sharpness examples use the same K and the same number of
monomial coordinates. On the prime group the scalar label is obtained
on the very same set, with the side calculated from its actual image. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

def rankTarget (k K : ℕ) : ℝ :=
  (((2:ℝ)^(k+3)*k)⁻¹)^(k-1) * Real.logb 2 (2*(K:ℝ))^(k-1)

def sideLimit (C : ℝ) (M K : ℕ) : ℝ :=
  (2:ℝ) ^ (Real.logb 2 (2*(M:ℝ)*K) ^ C)

variable {H : Type} [AddCommGroup H] [Fintype H] {r : ℕ}

def Popular (C : ℝ) (K : ℕ) (T : Finset H) :=
  (K:ℝ) ^ (-C) * Fintype.card H ≤ (T.card:ℝ)

def CubeCount (k K : ℕ) (A : H → Prop) :=
  Fintype.card H ^ (k+1) ≤ K * (univ.filter (inside (d := k) A)).card

def Exact {V : Type} [AddCommGroup V] (k : ℕ) (A : H → Prop) (q : H → V) :=
  ∀ x : Params k H, inside A x → alt (fun w => q (slot w x)) = 0

def VectorExample (k : ℕ) (C : ℝ) (K : ℕ) (A : H → Prop) (q : H → Fin r → ℤ) :=
  CubeCount k K A ∧ Exact k A q ∧
  ∀ T : Finset H, (∀ x ∈ T, A x) → Popular C K T →
    rankTarget k K ≤
      (Module.finrank ℚ (Submodule.span ℚ ((fun x i => (q x i:ℚ)) '' (T : Set H))) : ℝ)

def ScalarExample (k : ℕ) (C : ℝ) (K : ℕ) (A : H → Prop) (q : H → ℤ) :=
  Exact k A q ∧
  ∀ T : Finset H, (∀ x ∈ T, A x) → Popular C K T →
    ∀ (d : ℕ) (g : Fin d → ℝ) (N : ℕ),
      (N:ℝ) ≤ sideLimit C (((univ.filter A).image q).card) K →
      (∀ x ∈ T, ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ N) ∧
        (q x:ℝ) = ∑ i, (z i:ℝ) * g i) → rankTarget k K ≤ (d:ℝ)

def SharpExamples (k : ℕ) (C : ℝ) (K : ℕ) : Prop :=
  ∃ n b p r : ℕ, 0 < n ∧ 0 < r ∧ 4 ∣ b ∧ b^n < p ∧ p < 2*b^n ∧
    ∃ (hb : 0 < b) (hp : Nat.Prime p),
      letI : NeZero b := ⟨hb.ne'⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      (∃ (A : (Fin n → ZMod b) → Prop) (q : (Fin n → ZMod b) → Fin r → ℤ),
        VectorExample k C K A q) ∧
      (∃ (A : ZMod p → Prop) (q : ZMod p → Fin r → ℤ) (f : ZMod p → ℤ),
        VectorExample k C K A q ∧ ScalarExample k C K A f)

#print axioms SharpExamples
end Cyclic.Orders.Companion
end
