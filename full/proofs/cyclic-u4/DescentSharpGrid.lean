import CubeHierarchy
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Sharpness of the rank bound. On a product of two n-digit grids,
a nonzero bilinear form vanishes on at most the fraction 2/b.
Thus all n² coordinate products remain independent on larger subsets. -/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Finset
open scoped Classical
set_option autoImplicit false

abbrev Word (n b : ℕ) := Fin n → Fin b
abbrev Grid (n b : ℕ) := Word n b × Word n b
abbrev Index (n : ℕ) := Fin n × Fin n

variable {n b : ℕ}

def digit (x : Word n b) (i : Fin n) : ℚ := (x i).val

def dot (c : Fin n → ℚ) (x : Word n b) := ∑ i, c i * digit x i

lemma dot_pivot (c : Fin n → ℚ) {i : Fin n} (hi : c i ≠ 0)
    {x y : Word n b} (hx : dot c x = 0) (hy : dot c y = 0)
    (he : ∀ j, j ≠ i → x j = y j) : x = y := by
  have hd : dot c x = dot c y := hx.trans hy.symm
  unfold dot at hd
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => c j * digit y j)
    (mem_univ i)] at hd
  have hr : (∑ j ∈ univ.erase i, c j * digit x j) = ∑ j ∈ univ.erase i, c j * digit y j := by
    apply sum_congr rfl
    intro j hj
    simp only [digit,he j (mem_erase.mp hj).1]
  rw [hr] at hd
  have hi' := mul_left_cancel₀ hi (add_right_cancel hd)
  funext j
  by_cases h : j = i
  · subst j
    exact Fin.ext (Nat.cast_injective hi')
  · exact he j h

lemma dot_bound {c : Fin n → ℚ} {i : Fin n} (hi : c i ≠ 0) :
    num (fun x : Word n b => dot c x = 0) * (b:ℝ) ≤ size (Word n b) := by
  let P := fun x : Word n b => dot c x = 0
  let Q := fun _ : Fin b => True
  have hQ : num Q = (b:ℝ) := by simp [num,Q]
  change num P * (b:ℝ) ≤ _
  rw [← hQ,← num_prod]
  apply num_range _ (fun z => Function.update z.1 i z.2)
  rintro ⟨x,u⟩ ⟨y,v⟩ ⟨hx,_⟩ ⟨hy,_⟩ he
  apply Prod.ext
  · apply dot_pivot c hi hx hy
    intro j hj
    simpa only [Function.update_of_ne hj] using congrFun he j
  · simpa only [Function.update_self] using congrFun he i

def term (a : Index n) (x : Grid n b) := digit x.1 a.1 * digit x.2 a.2
def bilinear (c : Index n → ℚ) (x : Grid n b) := ∑ a, c a * term a x
def row (c : Index n → ℚ) (x : Word n b) (j : Fin n) := dot (fun i => c (i,j)) x

lemma bilinear_eq (c : Index n → ℚ) (x y : Word n b) :
    bilinear c (x,y) = dot (row c x) y := by
  simp only [bilinear,term,Fintype.sum_prod_type,dot,row,sum_mul,mul_assoc]
  rw [sum_comm]

theorem bilinear_bound {c : Index n → ℚ} {i j : Fin n} (h : c (i,j) ≠ 0) :
    num (fun x : Grid n b => bilinear c x = 0) * (b:ℝ) ≤ 2 * size (Grid n b) := by
  let W := Word n b
  let P := fun x : W => row c x j = 0
  have hP : num P * (b:ℝ) ≤ size W :=
    dot_bound (c := fun i => c (i,j)) (i := i) h
  rw [num_pairs (fun x y => bilinear c (x,y) = 0),sum_mul,size_prod]
  apply (sum_upper (P := P) (size W) (size W * b) ?_ ?_).trans
  · have hs := mul_le_mul_of_nonneg_right hP (size_nonneg W)
    change size W * size W + num P * (size W * b) ≤ 2 * (size W * size W)
    linarith only [hs]
  · intro x hx
    simp only [bilinear_eq]
    exact dot_bound (i := j) (c := row c x) hx
  · intro x _
    exact le_add_of_nonneg_of_le (size_nonneg W)
      (mul_le_mul_of_nonneg_right (num_le _) (by positivity))

def Dense (E : Set (Grid n b)) : Prop := 2 * size (Grid n b) < num E * (b:ℝ)

def eval (E : Set (Grid n b)) : (Index n → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun c := fun x => bilinear c x.val
  map_add' c d := by
    funext x
    simp only [bilinear,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' r c := by
    funext x
    simp only [bilinear,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum]

theorem eval_injective {E : Set (Grid n b)} (hE : Dense E) : Function.Injective (eval E) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  funext a
  rcases a with ⟨i,j⟩
  by_contra hn
  have h : num E ≤ num (fun x => bilinear c x = 0) :=
    num_mono (fun x hx => congrFun hc ⟨x,hx⟩)
  exact (not_le.mpr hE) ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg b)).trans
    (bilinear_bound (c := c) (i := i) (j := j) hn))

#print axioms bilinear_bound
#print axioms eval_injective

end Cyclic.DescentSharp
