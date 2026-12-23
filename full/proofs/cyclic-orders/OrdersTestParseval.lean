import OrdersPinCollision
import OrdersPartnersFlagDefs

/-! Finite Fourier analysis of integer-valued inputs.
The frequency grid is taken after the finite set is known.
Its order does not enter the growth budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Grid Z phase)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {m n M J : ℕ} {I X W : Type} [Fintype X] [Fintype W]
variable [NeZero M]

def wave (A : X → Z m) (f : X → ℂ) (v : Grid M m) := ∑ x, f x * phase (A x) v

lemma energy (A : X → Z m) (f : X → ℂ) (v : Grid M m) :
    ((‖wave A f v‖^2 : ℝ):ℂ) =
      ∑ x, ∑ y, f x * conj (f y) * phase (A x-A y) v := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,wave,map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [map_mul,Sharp.phase_sub_left]
  ring

theorem parseval (A : X → Z m) (f : X → ℂ)
    (h : ∀ x y i, ((A x-A y) i).natAbs < M) :
    (𝔼 v : Grid M m, ‖wave A f v‖^2) = (Pin.collision A f).re := by
  have he : (𝔼 v : Grid M m, ((‖wave A f v‖^2:ℝ):ℂ)) = Pin.collision A f := by
    have hh (x y : X) := Flag.phase_orth (h x y)
    simp only [energy,expect_sum_comm,← mul_expect,hh,
      sub_eq_zero,mul_ite,mul_one,mul_zero,Pin.collision]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hx : A x = A y <;> simp [hx]
  rw [← he]
  simp only [Complex.re_expect,Complex.ofReal_re]

theorem order (A : X → Z m) (B : W → Z m) :
    ∃ M : ℕ, 1 ≤ M ∧ (∀ x y i, ((A x-A y) i).natAbs < M) ∧
      ∀ x y i, ((B x-B y) i).natAbs < M := by
  let f := fun z : X × X × Fin m => ((A z.1-A z.2.1) z.2.2).natAbs
  let g := fun z : W × W × Fin m => ((B z.1-B z.2.1) z.2.2).natAbs
  refine ⟨univ.sup f + univ.sup g + 1,by omega,?_,?_⟩
  · intro x y i
    have h := le_sup (f:=f) (mem_univ (x,y,i))
    exact Nat.lt_succ_of_le (h.trans (Nat.le_add_right ..))
  intro x y i
  have h := le_sup (f:=g) (mem_univ (x,y,i))
  exact Nat.lt_succ_of_le (h.trans (Nat.le_add_left ..))

#print axioms parseval
end Cyclic.Orders.Joint.Test
end
