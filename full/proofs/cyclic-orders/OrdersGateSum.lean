import OrdersGateRestore

/-! The size bound for the restored coordinates depends
only on the dyadic frame and representation costs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}
namespace Frame
variable (P : Frame B r a)

def combine (v : I → Vec d) (f : Fin r → I → ℝ) (j : I) :=
  v j + ∑ i ∈ P.short, f i j • realZ (P.v i)

def cap (a : ℕ) : ℝ := limit a + (2:ℝ)^a * 2^(2*a+4)

omit [Fintype I] in
lemma combine_le (hr : r ≤ 2^a) {v : I → Vec d} {f : Fin r → I → ℝ}
    (hv : ∀ j, ‖v j‖ ≤ limit a) (hf : ∀ i j, |f i j| ≤ 1) (j : I) :
    ‖P.combine v f j‖ ≤ cap a := by
  have h (i : Fin r) (hi : i ∈ P.short) :
      ‖f i j • realZ (P.v i)‖ ≤ (2:ℝ)^(2*a+4) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf i j)).trans (mem_filter.mp hi).2
  have ht : (P.short.card:ℝ) ≤ 2^a := by
    exact_mod_cast (card_le_univ P.short).trans ((Fintype.card_fin _).le.trans hr)
  apply (norm_add_le _ _).trans
  refine add_le_add (hv j) ((norm_sum_le _ _).trans ((sum_le_sum h).trans ?_))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem combine_eval (v : I → Vec d) (f : Fin r → I → ℝ) (w : I → ℤ) :
    eval (P.combine v f) w = eval v w + ∑ i ∈ P.short, eval (f i) w • realZ (P.v i) := by
  rw [← eval_combination]
  simp only [combine,eval,smul_add,sum_add_distrib]

#print axioms combine_le
#print axioms combine_eval
end Frame
end Cyclic.Orders.Joint.Gate
end
