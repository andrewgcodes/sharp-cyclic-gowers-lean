import OrdersPinMoment
import GowersSlots

noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {X G : Type} [Fintype X] [AddCommGroup G] {k : ℕ}

def Matched (x : X → G) (f : X → ℂ) (ε : ℝ) : Prop :=
  ∀ a b c d, x a - x b = x c - x d →
    ‖f a * conj (f b) - f c * conj (f d)‖ ≤ ε

lemma count_le {x : X → G} (hx : Function.Injective x) (d : G) :
    count x d ≤ Fintype.card X := by
  calc
    _ ≤ ∑ _a : X, (1:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      by_cases h : ∃ b, x a - x b = d
      · obtain ⟨b,hb⟩ := h
        rw [sum_eq_single b]
        · simp [hb]
        · intro c _ hc
          exact if_neg (fun h => hc (hx (sub_right_injective (h.trans hb.symm))))
        · simp
      simp [show ∀ b, x a - x b ≠ d from not_exists.mp h]
    _ = _ := by simp

lemma coeff_bound (x : X → G) {f : X → ℂ} (hf : Gowers.Bdd f) (d : G) :
    ‖coeff x f d‖ ≤ count x d := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  split
  · rw [norm_mul,Complex.norm_conj]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
  exact norm_zero.le

theorem Matched.estimate {x : X → G} {f : X → ℂ} {ε : ℝ} (h : Matched x f ε)
    (a b : X) : ‖coeff x f (x a - x b) -
      (count x (x a - x b):ℂ) * (f a * conj (f b))‖ ≤ count x (x a - x b) * ε := by
  simp only [coeff,count,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  split
  next he => simpa using h c d a b he
  simp

end Cyclic.Orders.Joint.Pin
end
