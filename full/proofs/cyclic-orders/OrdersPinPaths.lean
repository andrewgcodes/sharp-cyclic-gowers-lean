import OrdersPinChain

/-! Weighted two-coordinate paths. Use the second-move success
probability directly as a thinning of both first-move endpoints.
The starting and finishing points have independent base laws. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {B C : Type} [Fintype B] [Fintype C]

def Success (μ : Law B) (w : B → ℝ) (R : B → B → ℝ) (α : ℝ) : Prop :=
  ∀ v : B → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i ≤ w i) →
    α * (μ.avg v)^2 ≤ μ.avg fun i => v i * μ.avg (fun j => v j * R i j)

def chance (ν : Law C) (w : B → C → ℝ) (T : B → C → C → ℝ) (i : B) (j : C) :=
  ν.avg fun l => w i l * T i j l

def paths (μ : Law B) (ν : Law C) (w : B → C → ℝ)
    (R : C → B → B → ℝ) (T : B → C → C → ℝ) :=
  ν.avg fun j => μ.avg fun i => w i j * μ.avg fun k =>
    (w k j * chance ν w T k j) * R j i k

theorem path_bound (μ : Law B) (ν : Law C) {α : ℝ} (ha : 0 ≤ α)
    (w : B → C → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hu : ∀ i j, w i j ≤ 1)
    (R : C → B → B → ℝ) (T : B → C → C → ℝ)
    (hr : ∀ j i k, 0 ≤ R j i k)
    (ht : ∀ i j l, 0 ≤ T i j l ∧ T i j l ≤ 1)
    (hR : ∀ j, Success μ (fun i => w i j) (R j) α)
    (hT : ∀ i, Success ν (w i) (T i) α) :
    α^3 * (μ.avg fun i => ν.avg (w i))^4 ≤ paths μ ν w R T := by
  let v := fun i j => w i j * chance ν w T i j
  have h₀ (i j) : 0 ≤ v i j := mul_nonneg (hw i j)
    (ν.le_avg fun l _ => mul_nonneg (hw _ _) (ht i j l).1)
  have h₁ (i j) : v i j ≤ w i j :=
    mul_le_of_le_one_right (hw i j)
      (ν.avg_of_le fun l _ => mul_le_one₀ (hu _ _) (ht i j l).1 (ht i j l).2)
  have h₂ : α * (μ.avg fun i => ν.avg (w i))^2 ≤ ν.avg fun j => μ.avg fun i => v i j := by
    rw [← μ.avg_swap ν v]
    apply (mul_le_mul_of_nonneg_left (μ.avg_sq _) ha).trans
    rw [← Law.avg_smul]
    exact μ.avg_mono fun i _ => hT i (w i) (hw i) (fun _ => le_rfl)
  rw [show α^3 * (μ.avg fun i => ν.avg (w i))^4 =
    α * (α * (μ.avg fun i => ν.avg (w i))^2)^2 by ring]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h₂ 2).trans
    (ν.avg_sq _)) ha).trans
  rw [← Law.avg_smul]
  refine ν.avg_mono fun j _ => (hR j (fun i => v i j) (fun i => h₀ i j)
    (fun i => h₁ i j)).trans ?_
  exact μ.avg_mono fun i _ => mul_le_mul_of_nonneg_right (h₁ i j)
    (μ.le_avg fun k _ => mul_nonneg (h₀ k j) (hr j i k))

#print axioms path_bound
end Cyclic.Orders.Joint.Pin
end
