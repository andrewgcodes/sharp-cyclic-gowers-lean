import OrdersRebaseExact

/-! Multiplying by the taper keeps the disk bound. On
a short step its cost is the sum of the variation of the
original weight and that of the taper. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
variable {z : Vec (r+(b+1))} {δ : ℝ}
variable {θ η : ℝ} {lam₀ lam₁ : ℂ}


lemma taper_bound (ht : θ ∈ Set.Icc (0:ℝ) 1) (h : ‖lam₀‖ ≤ 1) :
    ‖(θ:ℂ)*lam₀‖ ≤ 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_one₀ ht.2 (norm_nonneg _) h

lemma taper_shrink (ht : θ ∈ Set.Icc (0:ℝ) 1) (w : ℂ) :
    ‖(θ:ℂ)*w‖ ≤ ‖w‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma taper_variation (ht : η ∈ Set.Icc (0:ℝ) 1) (h : ‖lam₀‖ ≤ 1) :
    ‖(η:ℂ)*lam₁ - (θ:ℂ)*lam₀‖ ≤ ‖lam₁-lam₀‖ + |η-θ| := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((η:ℂ)*lam₀) _).trans ?_
  rw [← mul_sub,← sub_mul,← Complex.ofReal_sub]
  refine add_le_add (taper_shrink ht _) ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) h

lemma taper_rate (hB : 1 ≤ B) (hδ : 0 ≤ δ) : B*(2*δ)+8*δ ≤ 32*B*δ := by
  nlinarith [mul_le_mul_of_nonneg_right hB hδ]

lemma large_rate (hB : 1 ≤ B) (hδ : 1/8 ≤ δ) : 2 ≤ 32*B*δ := by
  have hn : 0 ≤ δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hB hn]

#print axioms taper_bound
#print axioms taper_shrink
#print axioms taper_variation
#print axioms taper_rate
#print axioms large_rate

end Cyclic.Orders.Joint.Rebase
end
