import OrdersUnitsNearFourGateDefs

/-! Write a quadratic in augmented coordinates, with the zeroth
coordinate equal to one. In a translation vector that coordinate
is zero. Repeated monomial slots are independent formal variables. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open Finset
open scoped Classical
set_option autoImplicit false
variable {r s : ℕ}

def Z (x : ℝ) : Prop := ∃ n : ℤ, x = n

namespace Z

lemma zero : Z 0 := ⟨0,by simp⟩
lemma one : Z 1 := ⟨1,by simp⟩

lemma add {a b : ℝ} (ha : Z a) (hb : Z b) : Z (a+b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m+n,by simp⟩

lemma sub {a b : ℝ} (ha : Z a) (hb : Z b) : Z (a-b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m-n,by simp⟩

lemma mul {a b : ℝ} (ha : Z a) (hb : Z b) : Z (a*b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m*n,by simp⟩

lemma sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Z (f i)) : Z (∑ i, f i) := by
  unfold Z at h
  choose z hz using h
  exact ⟨∑ i, z i,by simp [hz]⟩

end Z

abbrev Quad (r : ℕ) := Fin (r+1) → Fin (r+1) → ℝ
abbrev Col (r s : ℕ) := Letter (r+1) s → ℝ

def aug (v : Vec r) : Vec (r+1) := Fin.cons 1 v
def step (u : Vec (r+1)) : Vec (r+1) := fun i => if i = 0 then 0 else u i
def X (v : Col r s) : Vec (r+1) := fun i => if i = 0 then v .base else v (.x i)
def T (v : Col r s) : Vec (r+1) := fun i => if i = 0 then v (.x 0) else v (.pair 0 i)
def Y (v : Col r s) : Vec s := fun j => v (.y j)
def pairs (v : Col r s) : Quad r := fun i j =>
  if i = 0 then X v j else if j = 0 then X v i else v (.pair i j)

@[simp] lemma aug_zero (v : Vec r) : aug v 0 = 1 := Fin.cons_zero _ _
@[simp] lemma aug_succ (v : Vec r) (i : Fin r) : aug v i.succ = v i := Fin.cons_succ _ _ _
@[simp] lemma step_zero (v : Vec (r+1)) : step v 0 = 0 := if_pos rfl
@[simp] lemma X_zero (v : Col r s) : X v 0 = v .base := if_pos rfl
@[simp] lemma T_zero (v : Col r s) : T v 0 = v (.x 0) := if_pos rfl
@[simp] lemma step_add (u v : Vec (r+1)) (i) : step (u+v) i = step u i + step v i := by
  by_cases hi : i = 0 <;> simp [step,hi]

lemma aug_add (u x : Vec (r+1)) (i) :
    aug (tail (u+x)) i = step u i + aug (tail x) i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [step,tail]

def lin (a : Quad r) (v : Quad r) : ℝ := ∑ i, ∑ j, a i j * v i j
def eval (a : Quad r) (v : Vec r) : ℝ := lin a (square (aug v))
def inc (a : Quad r) (u x : Vec (r+1)) : ℝ :=
  lin a (fun i j => step u i * x j + step u j * x i + step u i * step u j * x 0)

def Whole (a : Quad r) : Prop := ∀ i j, Z (a i j)
def Small (a : Quad r) : Prop := ∀ i j, |a i j| ≤ 1

lemma Whole.eval_int {a : Quad r} (ha : Whole a) {x : Vec r} (hx : Nil.integral x) :
    Z (eval a x) := by
  have h (i) : Z (aug x i) := by
    cases i using Fin.cases with
    | zero => exact Z.one
    | succ i => exact hx i
  exact Z.sum fun i => Z.sum fun j => (ha i j).mul ((h i).mul (h j))

lemma Whole.inc_int {a : Quad r} (ha : Whole a) {u x : Vec (r+1)}
    (hu : Nil.integral u) (hx : ∀ i, Z (x i)) : Z (inc a u x) := by
  have h (i) : Z (step u i) := by unfold step;split;exact Z.zero;exact hu _
  exact Z.sum fun i => Z.sum fun j => (ha i j).mul
    ((((h i).mul (hx j)).add ((h j).mul (hx i))).add (((h i).mul (h j)).mul (hx 0)))

lemma inc_aug (a : Quad r) (u x : Vec (r+1)) :
    inc a u (aug (tail x)) = eval a (tail (u+x)) - eval a (tail x) := by
  simp only [inc,eval,lin,square,aug_add,aug_zero,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma inc_add (a : Quad r) (u x y : Vec (r+1)) :
    inc a u (x+y) = inc a u x + inc a u y := by
  simp only [inc,lin,Pi.add_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma inc_scale (a : Quad r) (u x : Vec (r+1)) (c : ℝ) :
    inc a u (c • x) = c * inc a u x := by
  simp only [inc,lin,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma inc_comp (a : Quad r) (u v x : Vec (r+1)) :
    inc a (u+v) x = inc a v x + inc a u (x + x 0 • step v) := by
  simp only [inc,lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,step_add,step_zero,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

@[simp] lemma inc_zero (a : Quad r) (x : Vec (r+1)) : inc a 0 x = 0 := by
  simp [inc,lin,step]

@[simp] lemma inc_zero_arg (a : Quad r) (u : Vec (r+1)) : inc a u 0 = 0 := by
  simp [inc,lin]

#print axioms inc_aug
#print axioms inc_comp
end Cyclic.Orders.NearFour.Gate.Compiler
end
