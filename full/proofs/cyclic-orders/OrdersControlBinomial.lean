import OrdersModelCube
import Mathlib.Algebra.Polynomial.Taylor

/-! Real binomial polynomials with their integer-value and degree laws. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Polynomial
set_option autoImplicit false

def bin : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => bin n t * (t-n) / ((n:ℝ)+1)

@[simp] lemma bin_zero (t : ℝ) : bin 0 t = 1 := rfl
@[simp] lemma bin_one (t : ℝ) : bin 1 t = t := by simp [bin]
@[simp] lemma bin_at_zero (n : ℕ) : bin (n+1) 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [bin,ih,zero_mul,zero_div]

lemma bin_succ (n : ℕ) (t : ℝ) : bin (n+1) t = bin n t * (t-n) / ((n:ℝ)+1) := rfl

lemma bin_step (n : ℕ) (t : ℝ) : bin (n+1) (t+1) = bin (n+1) t + bin n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bin_succ (n+1),bin_succ (n+1),ih,bin_succ n,Nat.cast_succ]
    field_simp
    ring

lemma bin_nat (n m : ℕ) : bin n (m:ℝ) = (m.choose n:ℝ) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ,bin_step,ih,ih,Nat.choose_succ_succ,Nat.cast_add,add_comm]

lemma bin_int (n : ℕ) (z : ℤ) : ∃ y : ℤ, bin n z = y := by
  induction n generalizing z with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    induction z using Int.induction_on with
    | zero => exact ⟨0,by simp⟩
    | succ m _ => exact ⟨(m+1).choose (n+1),by push_cast;rw [← Nat.cast_succ,bin_nat]⟩
    | pred m h =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb⟩ := ih (-↑m-1)
      refine ⟨a-b,?_⟩
      rw [Int.cast_sub a b,← ha,← hb]
      have he := bin_step n ((-↑m-1:ℤ):ℝ)
      rw [Int.cast_sub,Int.cast_one,sub_add_cancel] at he
      rw [Int.cast_sub,Int.cast_one,he,add_sub_cancel_right]

lemma bin_deg {X : Type} (D : Grading X) {f : X → ℝ} (hf : D.deg 1 f) (n : ℕ) :
    D.deg n (fun x => bin n (f x)) := by
  induction n with
  | zero => exact D.const _
  | succ n ih =>
    simp only [bin,div_eq_inv_mul]
    exact D.scale _ (D.mul ih (D.sub hf (D.const _)))

def uni : Grading ℝ where
  deg n f := ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t, f t = p.eval t
  const x := ⟨C x,by simp,by simp⟩
  mono := by
    rintro _ _ _ h ⟨p,hp,he⟩
    exact ⟨p,hp.trans h,he⟩
  add := by
    rintro _ _ _ ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    exact ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),fun t => by simp [he,hf]⟩
  mul := by
    rintro _ _ _ _ ⟨p,hp,he⟩ ⟨q,hq,hf⟩
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun t => by simp [he,hf]⟩

lemma uni_id : uni.deg 1 id := ⟨X,by simp,by simp⟩

theorem bin_poly (n : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t : ℝ, bin n t = p.eval t :=
  bin_deg uni uni_id n

#print axioms bin_int
#print axioms bin_poly
end Cyclic.Orders.Nil.Period
