import OrdersGeneratorBox
import Mathlib.Algebra.Order.Floor.Ring

/-! A real vector of bounded norm with a fixed residue is
encoded by one bounded integer per entry, even when the chosen
representative of the residue has unbounded height. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open NearFour.Exact (sums sums_iff)
open Denom.Exact (IBox ev)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I : Type} {n d : ℕ}

def Integral (x : I → ℝ) : Prop := ∀ i, ∃ a : ℤ, x i = a
def Bounded (n : ℕ) (x : I → ℝ) : Prop := ∀ i, |x i| ≤ (2:ℝ)^n

lemma Integral.zero : Integral (0 : I → ℝ) := fun _ => ⟨0,by simp⟩

lemma Integral.add {x y : I → ℝ} (hx : Integral x) (hy : Integral y) :
    Integral (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by rw [Pi.add_apply,ha,hb,Int.cast_add]⟩

lemma Integral.zsmul {x : I → ℝ} (hx : Integral x) (a : ℤ) :
    Integral (a • x) := by
  intro i
  obtain ⟨b,hb⟩ := hx i
  exact ⟨a*b,by rw [Pi.smul_apply,hb,zsmul_eq_mul,Int.cast_mul]⟩

lemma Integral.sum {J : Type} {s : Finset J} {f : J → I → ℝ}
    (h : ∀ i ∈ s, Integral (f i)) : Integral (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Integral.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma Bounded.sum {J : Type} [Fintype J] {f : J → I → ℝ} (h : ∀ j, Bounded n (f j))
    (hc : Fintype.card J ≤ 2^d) : Bounded (d+n) (∑ j, f j) := by
  intro i
  rw [Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ => h j i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

abbrev Digit (n : ℕ) := ↥(Icc (-(2^n:ℤ)) (2^n:ℤ))

lemma digit_bound (n : ℕ) : Fintype.card (Digit n) ≤ 2^(n+2) := by
  unfold Digit
  rw [Fintype.card_coe,Int.card_Icc,pow_add]
  have h : 1 ≤ (2:ℕ)^n := Nat.one_le_two_pow
  have e : ((2:ℕ)^n:ℤ) = (2:ℤ)^n := by push_cast; rfl
  omega

def decode (z : I → Digit n) (v : I → ℝ) : I → ℝ :=
  fun i => ((z i).val:ℝ) + Int.fract (v i)

theorem encode {x v : I → ℝ} (hx : Bounded n x) (hv : Integral (x-v)) :
    ∃ z : I → Digit n, decode z v = x := by
  have hh (i) : ⌊x i⌋ ∈ Icc (-(2^n:ℤ)) (2^n:ℤ) := by
    obtain ⟨ha,hb⟩ := abs_le.mp (hx i)
    apply mem_Icc.mpr
    exact ⟨Int.le_floor.mpr (by push_cast;exact ha),Int.floor_le_floor
      (show x i ≤ (((2:ℤ)^n:ℤ):ℝ) by push_cast;exact hb) |>.trans_eq (Int.floor_intCast _)⟩
  refine ⟨fun i => ⟨_,hh i⟩,?_⟩
  funext i
  obtain ⟨a,ha⟩ := hv i
  rw [Pi.sub_apply,sub_eq_iff_eq_add'] at ha
  change (⌊x i⌋:ℝ) + Int.fract (v i) = x i
  rw [show Int.fract (v i) = Int.fract (x i) by rw [ha,Int.fract_add_intCast]]
  exact Int.floor_add_fract _

#print axioms encode
end Cyclic.Orders.Joint.Menu
end
