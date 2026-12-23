import GowersFourier
import GowersSlots

/-! The fourth-power kernel is an autocorrelation of an
autocorrelation, with the positive Fourier sign on the last shift. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ}

def fourthFn (f : ZMod p → ℂ) (a b t x : ZMod p) :=
  f x * conj (f (x+a) * f (x+b)) * f (x+a+b+t)

theorem fourthFn_bdd {f : ZMod p → ℂ} (hf : Bdd f) (a b t : ZMod p) :
    Bdd (fourthFn f a b t) := by
  intro x
  simp only [fourthFn,norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (mul_le_one₀ (hf _) (by positivity)
    (mul_le_one₀ (hf _) (norm_nonneg _) (hf _))) (norm_nonneg _) (hf _)

variable [NeZero p]

theorem fourth_raw (g : ZMod p → ℂ) (t : ZMod p) :
    (𝔼 a, 𝔼 b, 𝔼 x, fourthFn g a b t x) =
      ∑ ξ, (↑(‖hat g ξ‖^4) : ℂ) * chi ξ t := by
  have ha : (𝔼 a, 𝔼 b, 𝔼 x, fourthFn g a b t x) = autocorr (autocorr g) t := by
    rw [autocorr]
    apply expect_congr rfl
    intro a _
    rw [expect_comm,autocorr,autocorr,conj_expect,expect_mul]
    apply expect_congr rfl
    intro x _
    rw [mul_expect]
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro b
    change fourthFn g a b t x = conj (conj (g x) * g (x+a)) *
      (conj (g (x+b)) * g (x+b+(a+t)))
    rw [fourthFn,map_mul,map_mul,Complex.conj_conj,show x+b+(a+t)=x+a+b+t by abel]
    ring
  rw [ha,autocorr_expansion]
  simp only [hat_autocorr,Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul]

theorem fourth_le_one {g : ZMod p → ℂ} (hg : Bdd g) :
    ∑ ξ, ‖hat g ξ‖^4 ≤ 1 := by
  have hm := spectrum_mass hg
  refine le_trans (sum_le_sum ?_) hm
  intro ξ _
  have h : ‖hat g ξ‖^2 ≤ 1 :=
    (single_le_sum (f := fun x => ‖hat g x‖^2) (fun _ _ => sq_nonneg _) (mem_univ ξ)).trans hm
  rw [show (4:ℕ) = 2+2 from rfl,pow_add]
  exact mul_le_of_le_one_right (sq_nonneg _) h

#print axioms fourth_raw
#print axioms fourth_le_one
end Cyclic.Orders.Flag
end
