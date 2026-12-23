import OrdersArrayLiftEvaluation

/-! Evaluation at an integer sample preserves the full
integer lattice. On each coefficient axis it can only
increase the original weight, so it also preserves every
filtration level. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable (G : Model d) (m : ℕ)
open Nil (axis axis_self)
open Finsupp (degree)


variable (h : Closed G m)

lemma project_zero (z : Sample m) : projectAt G m h z 0 = 0 := by
  unfold projectAt
  rw [Nil.Raw.encode_zero]
  exact value_zero G m z

theorem project_integral {z : Sample m} (hz : Nil.integral z)
    {x : Vec (dim G m)} (hx : Nil.integral x) : Nil.integral (projectAt G m h z x) := by
  suffices ∀ n : ℕ, n ≤ dim G m → Nil.integral (projectAt G m h z (Nil.cut x n)) by
    simpa only [Nil.cut_full] using this (dim G m) le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [Nil.cut_zero,project_zero]
    exact Nil.integral_zero
  | succ n ih =>
    let a : Fin (dim G m) := ⟨n,hn⟩
    obtain ⟨t,ht⟩ := hx a
    rw [(raw G m h).model.cut_succ x a,project_mul,ht]
    exact G.mul_integral (ih (by omega)) (project_axis_integral G m h hz a t)

theorem project_level (z : Sample m) {x : Vec (dim G m)}
    (hx : (raw G m h).model.level i x) : G.level i (projectAt G m h z x) := by
  suffices ∀ n : ℕ, n ≤ dim G m → G.level i (projectAt G m h z (Nil.cut x n)) by
    simpa only [Nil.cut_full] using this (dim G m) le_rfl
  intro n hn
  induction n with
  | zero =>
    rw [Nil.cut_zero,project_zero]
    exact G.level_zero _
  | succ n ih =>
    let a : Fin (dim G m) := ⟨n,hn⟩
    rw [(raw G m h).model.cut_succ x a,project_mul,project_axis]
    refine G.level_mul (ih (by omega)) ?_
    by_cases hu : i ≤ G.w (letter G m a)
    · exact G.level_mono hu (G.axis_level _ _)
    have ha : (raw G m h).model.w a < i :=
      lt_of_le_of_lt (weight_le (order G m a)) (lt_of_not_ge hu)
    rw [hx a ha,zero_mul]
    intro b _
    simp [axis]

def projection {z : Sample m} (hz : Nil.integral z) : (raw G m h).model.Hom G where
  toFun := projectAt G m h z
  mul := project_mul G m h z
  level := fun _ _ hx => project_level G m h z hx
  lattice := fun _ hx => project_integral G m h hz hx

#print axioms project_zero
#print axioms project_integral
#print axioms project_level
#print axioms projection

end Cyclic.Orders.Joint.ArrayLift
end
