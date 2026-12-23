import OrdersGateSplit

/-! On input words, specify one bounded integral
representation of each measured discrepancy. -/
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

structure Represents (A : I → Z m) (F : I → G) (B : Fin d → G)
    (u : (I → ℤ) → Z d) (q a : ℕ) : Prop where
  match_word : ∀ w, Tests A q w → eval F w = read B (u w)
  size : ∀ w, Tests A q w → ‖realZ (u w)‖ ≤ (2:ℝ)^a

theorem Represents.restrict (R : Represents A F B u q a) (h : n ≤ q) :
    Represents A F B u n a :=
  ⟨fun w hw => R.match_word w ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) h),hw.2⟩,
   fun w hw => R.size w ⟨hw.1.trans (Nat.pow_le_pow_right (by decide) h),hw.2⟩⟩

lemma eval_vector (f : I → Vec d) (w : I → ℤ) (i : Fin d) :
    eval f w i = eval (fun x => f x i) w := by
  simp only [eval,Finset.sum_apply,Pi.smul_apply]

lemma eval_combination (S : Finset (Fin r)) (v : Fin r → Vec d)
    (f : Fin r → I → ℝ) (w : I → ℤ) :
    eval (fun x => ∑ i ∈ S, f i x • v i) w = ∑ i ∈ S, eval (f i) w • v i := by
  simp only [eval,smul_sum,sum_smul,smul_assoc]
  rw [sum_comm]

#print axioms eval_combination
end Cyclic.Orders.Joint.Gate
end
