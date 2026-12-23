import OrdersRecloseTube

/-! Round the basis coefficients at once. Only
coefficients of short vectors in the true kernel can have a
fractional part. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k A t : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (M : ℝ)


theorem round_kernel {B : ℝ} (hB : 0 ≤ B) (b : Fin d → Vec d) (a : Vec d)
    (hb : ∀ i, integral (b i))
    (hc : ∀ i, (∃ n : ℤ, a i = n) ∨ (χ (b i) = 0 ∧ ‖b i‖ ≤ B))
    {x : Vec d} (hx : x = ∑ i, a i • b i) :
    ∃ u : Vec d, χ u = 0 ∧ ‖u‖ ≤ d*B ∧ integral (x-u) := by
  have hu (i : Fin d) : χ (Int.fract (a i) • b i) = 0 ∧
      ‖Int.fract (a i) • b i‖ ≤ B := by
    rcases hc i with ⟨m,hm⟩|⟨hk,hs⟩
    · simp [hm,hB]
    rw [map_smul,hk,smul_zero,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact ⟨rfl,(mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans hs⟩
  refine ⟨∑ i, Int.fract (a i) • b i,?_,?_,?_⟩
  · rw [map_sum]
    exact sum_eq_zero fun i _ => (hu i).1
  · refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => B)
      (fun i _ => (hu i).2)).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hx,← sum_sub_distrib]
  apply (mem_integers _).mp
  refine (integers d).sum_mem fun i _ => ?_
  rw [← sub_smul,Int.fract,sub_sub_cancel,Int.cast_smul_eq_zsmul]
  exact (integers d).smul_mem _ ((mem_integers _).mpr (hb i))

#print axioms round_kernel

end Cyclic.Orders.Joint.Reclose
end
