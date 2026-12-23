import OrdersSlideReduce

/-! For small lifts, equality of two short graph sums
forces exact equality of lift sums. Cancel the digits first,
then recover the remaining padding. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {p r u : ℕ} [Fact (Nat.Prime p)]

lemma small_zero {f : I → ℝ} (hf : f ∈ Small A s) {w : I → ℤ}
    (hw : cost w ≤ 2^n) (hs : n+2 ≤ s) (ha : eval A w = 0) :
    eval f w = 0 := by
  obtain ⟨hf,L,hL⟩ := hf
  have he : quotient (eval f w) = 0 := by
    rw [← Menu.eval_map]
    simp only [hL,Menu.eval_map,ha,map_zero]
  apply residue_unique (he.trans (map_zero quotient).symm)
  rw [sub_zero]
  have hu := Test.eval_abs hf w
  have hh : (cost w:ℝ) ≤ 2^n := by exact_mod_cast hw
  have hb := mul_le_mul hh (mul_le_mul_of_nonneg_left (eps_le hs)
    (by norm_num : (0:ℝ) ≤ 3)) (mul_nonneg (by norm_num) (eps_pos s).le) (by positivity)
  refine (hu.trans hb).trans_lt ?_
  rw [eps,pow_add]
  field_simp
  norm_num

omit [Fintype W] [Nonempty W] in
theorem pad_recovery {b : Fin r → I} (hi : Function.Injective (A ∘ z))
    (x y : W × (Fin r → Fin p)) (he : eval A (word z b x) = eval A (word z b y))
    (hd : x.2 = y.2) : x = y := by
  rw [digit_read,digit_read,hd,add_left_inj] at he
  have hp := Fact.out (p:=Nat.Prime p)
  refine Prod.ext (hi ?_) hd
  change A (z x.1) = A (z y.1)
  funext j
  have h := congrFun he j
  simp only [Pi.smul_apply,smul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) h

#print axioms small_zero
#print axioms pad_recovery
end Cyclic.Orders.Joint.Slide
end
