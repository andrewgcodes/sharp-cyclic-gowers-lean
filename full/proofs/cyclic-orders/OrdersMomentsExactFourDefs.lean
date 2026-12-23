import OrdersFibreExactFourDefs
import Mathlib.Algebra.Order.Round

/-! The saturation hypothesis records only preservation of integral
relations among centered lifts. Its target may be a whole joint vector. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

variable {p d : ℕ}

def rep (x : ZMod p) : ℤ :=
  (x.val:ℤ) - (p:ℤ) * round ((x.val:ℝ)/p)

def gridLift (U : Fin d → ZMod p) (x : ZMod p) : Fin d → ℤ :=
  fun i => rep (U i * x)

def Respects {V : Type} [AddCommGroup V] (U : Fin d → ZMod p) (M : ZMod p → V) : Prop :=
  ∃ Γ : Submodule ℤ ((Fin d → ℤ) × V), (∀ x, (gridLift U x,M x) ∈ Γ) ∧
    ∀ z : V, (0,z) ∈ Γ → z = 0

def Saturation : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p → ∀ {d : ℕ}, d ≤ A*n^2 →
    ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V]
      (U : Fin d → ZMod p) (M : ZMod p → V), 1 ∈ Set.range U → Respects U M →
    (univ.filter (Bohr U (eps (A*n))) |>.image M).card ≤ 2^(A*n^3) →
    ∃ r ≤ C*n^2, ∃ T : Fin r → ZMod p, Set.range U ⊆ Set.range T ∧
      ∀ x, Bohr T (eps (C*n)) x → M x = 0

lemma rep_real [NeZero p] (x : ZMod p) : (rep x : ℝ) = p * center x := by
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [rep,center,Int.cast_sub,Int.cast_natCast,Int.cast_mul]
  field_simp

lemma rep_cast [NeZero p] (x : ZMod p) : (rep x : ZMod p) = x := by simp [rep]

lemma rep_abs [NeZero p] (x : ZMod p) : |rep x| ≤ (p:ℤ) := by
  have h : |(rep x:ℝ)| ≤ (p:ℝ) := by
    rw [rep_real,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((center_bound _).trans (by norm_num))
  exact_mod_cast h

#print axioms rep_real
end Cyclic.Orders.NearFour.Exact
end
