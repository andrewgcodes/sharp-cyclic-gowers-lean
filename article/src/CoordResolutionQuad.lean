import Coord
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Binomial quadratic coordinates
The symmetric matrix records second differences. Its diagonal multiplies
binomial polynomials, so the integer lattice is stable under integer shifts.
-/
noncomputable section
namespace Cyclic.Coord.Resolution
open Finset
set_option autoImplicit false
variable {d : ℕ}

abbrev Mat (d : ℕ) := Sym2 (Fin d) → ℝ
abbrev Func (d : ℕ) := Vec d → ℝ

def IsZ (r : ℝ) := ∃ z : ℤ, r = z

lemma IsZ.add {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x+y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x+y,by simp⟩

lemma IsZ.sub {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x-y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x-y,by simp⟩

lemma IsZ.mul {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x*y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x*y,by simp⟩

lemma IsZ.neg {x : ℝ} (hx : IsZ x) : IsZ (-x) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨-x,by simp⟩

lemma IsZ.zero : IsZ 0 := ⟨0,by simp⟩
lemma IsZ.one : IsZ 1 := ⟨1,by simp⟩

lemma IsZ.sum {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, IsZ (f i)) :
    IsZ (∑ i, f i) := by
  unfold IsZ at hf
  choose z hz using hf
  exact ⟨∑ i, z i, by simp [hz]⟩

lemma IsZ.binom {x : ℝ} (hx : IsZ x) : IsZ (x*(x-1)/2) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨z,hz⟩ := Int.even_mul_pred_self x
  have h' : (x : ℝ) * (x - 1) = (z : ℝ) + z := by exact_mod_cast hz
  exact ⟨z,by rw [h']; ring⟩

def dot (v x : Vec d) : ℝ := ∑ i, v i * x i
def diag (A : Mat d) : Vec d := fun i => A s(i,i)
def row (A : Mat d) (i : Fin d) : Vec d := fun j => A s(i,j)
def lin (A : Mat d) (x : Vec d) : Vec d := fun i => dot (row A i) x
def quad (A : Mat d) (x : Vec d) : ℝ := (dot (lin A x) x - dot (diag A) x) / 2
def ev (A : Mat d) (B : Vec d) (c : ℝ) (x : Vec d) := c + dot B x + quad A x

@[simp] lemma dot_zero (x : Vec d) : dot x 0 = 0 := by simp [dot]
@[simp] lemma zero_dot (x : Vec d) : dot 0 x = 0 := by simp [dot]
lemma dot_comm (x y : Vec d) : dot x y = dot y x := by simp [dot,mul_comm]
lemma dot_add (x y z : Vec d) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,sum_add_distrib]
lemma add_dot (x y z : Vec d) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]
lemma dot_sub (x y z : Vec d) : dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub,sum_sub_distrib]
lemma sub_dot (x y z : Vec d) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]
@[simp] lemma dot_neg (x y : Vec d) : dot x (-y) = -dot x y := by simp [dot]
@[simp] lemma neg_dot (x y : Vec d) : dot (-x) y = -dot x y := by simp [dot]
lemma dot_smul (x y : Vec d) (r : ℝ) : dot x (r • y) = r * dot x y := by
  simp [dot,mul_sum,mul_left_comm]
lemma smul_dot (x y : Vec d) (r : ℝ) : dot (r • x) y = r * dot x y := by
  simp [dot,mul_sum,mul_assoc]
@[simp] lemma dot_axis (x : Vec d) (i : Fin d) (t : ℝ) : dot x (axis i t) = x i * t := by
  simp [dot,axis,mul_ite]
@[simp] lemma axis_dot (x : Vec d) (i : Fin d) (t : ℝ) : dot (axis i t) x = x i * t := by
  rw [dot_comm,dot_axis]

@[simp] lemma lin_zero (A : Mat d) : lin A 0 = 0 := by ext; simp [lin]
@[simp] lemma zero_lin (x : Vec d) : lin 0 x = 0 := by ext; simp [lin,row,dot]
@[simp] lemma lin_neg (A : Mat d) (x : Vec d) : lin A (-x) = -lin A x := by ext; simp [lin]
lemma lin_add (A : Mat d) (x y : Vec d) : lin A (x+y) = lin A x + lin A y := by
  ext; simp [lin,dot_add]
lemma add_lin (A B : Mat d) (x : Vec d) : lin (A+B) x = lin A x + lin B x := by
  ext; simp [lin,row,dot,add_mul,sum_add_distrib]
lemma smul_lin (A : Mat d) (x : Vec d) (r : ℝ) : lin (r • A) x = r • lin A x := by
  ext; simp [lin,row,dot,mul_sum,mul_assoc]
lemma lin_smul (A : Mat d) (x : Vec d) (r : ℝ) : lin A (r • x) = r • lin A x := by
  ext; simp [lin,dot_smul]
@[simp] lemma lin_axis (A : Mat d) (i j : Fin d) (t : ℝ) :
    lin A (axis i t) j = A s(j,i) * t := dot_axis (row A j) i t
lemma lin_symm (A : Mat d) (x y : Vec d) : dot (lin A x) y = dot (lin A y) x := by
  simp only [lin,row,dot,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [Sym2.eq_swap (a := i) (b := j)]
  ring

@[simp] lemma quad_zero (A : Mat d) : quad A 0 = 0 := by simp [quad]
@[simp] lemma zero_quad (x : Vec d) : quad 0 x = 0 := by simp [quad,diag,dot]
lemma quad_add (A : Mat d) (x y : Vec d) :
    quad A (x+y) = quad A x + quad A y + dot (lin A x) y := by
  rw [quad,lin_add,add_dot,dot_add,dot_add,dot_add,lin_symm A y x,quad,quad]
  ring
lemma add_quad (A B : Mat d) (x : Vec d) : quad (A+B) x = quad A x + quad B x := by
  have he : diag (A+B) = diag A + diag B := rfl
  rw [quad,add_lin,he,add_dot,add_dot,quad,quad]
  ring
lemma smul_quad (A : Mat d) (x : Vec d) (r : ℝ) : quad (r • A) x = r * quad A x := by
  have he : diag (r • A) = r • diag A := rfl
  rw [quad,smul_lin,he,smul_dot,smul_dot,quad]
  ring
lemma quad_axis (A : Mat d) (i : Fin d) (t : ℝ) :
    quad A (axis i t) = A s(i,i) * (t*(t-1)/2) := by
  simp only [quad,dot_axis,lin_axis,diag]
  ring

@[simp] lemma ev_zero (A : Mat d) (B : Vec d) (c : ℝ) : ev A B c 0 = c := by simp [ev]
@[simp] lemma ev_axis (A : Mat d) (B : Vec d) (c : ℝ) (i : Fin d) :
    ev A B c (axis i 1) = c + B i := by simp [ev,quad_axis]
lemma ev_second (A : Mat d) (B : Vec d) (c : ℝ) (i j : Fin d) :
    ev A B c (axis i 1 + axis j 1) - ev A B c (axis i 1) -
    ev A B c (axis j 1) + ev A B c 0 = A s(i,j) := by
  simp [ev,dot_add,quad_add,quad_axis,Sym2.eq_swap (a := j) (b := i)]
  ring

lemma ev_unique {A A' : Mat d} {B B' : Vec d} {c c' : ℝ}
    (he : ∀ x, ev A B c x = ev A' B' c' x) : A = A' ∧ B = B' ∧ c = c' := by
  have hc : c = c' := by simpa using he 0
  refine ⟨?_,?_,hc⟩
  · funext p
    induction p using Sym2.ind with
    | _ i j => rw [← ev_second A B c i j,← ev_second A' B' c' i j,he,he,he,he]
  · ext i
    simpa [hc] using he (axis i 1)

lemma dot_int {v x : Vec d} (hv : integral v) (hx : integral x) : IsZ (dot v x) :=
  IsZ.sum (fun i => IsZ.mul (hv i) (hx i))

lemma lin_int {A : Mat d} {x : Vec d} (hA : ∀ p, IsZ (A p)) (hx : integral x) :
    integral (lin A x) := fun i => dot_int (fun j => hA s(i,j)) hx

lemma quad_int {A : Mat d} {x : Vec d} (hA : ∀ p, IsZ (A p)) (hx : integral x) :
    IsZ (quad A x) := by
  suffices ∀ n : ℕ, n ≤ d → IsZ (quad A (cut x n)) by simpa using this d le_rfl
  intro n hn
  induction n with
  | zero => simpa using IsZ.zero
  | succ n ih =>
    let i : Fin d := ⟨n,hn⟩
    have he : cut x (n+1) = cut x n + axis i (x i) := by
      ext j
      by_cases h : j = i
      · simp [cut,h,i]
      have h' : j.val < n+1 ↔ j.val < n := by have : j.val ≠ n := fun e => h (Fin.ext e); omega
      simp [cut,axis,h,h']
    have hc : integral (cut x n) := by
      intro j
      by_cases h : j.val < n
      · simpa [cut,h] using hx j
      exact ⟨0,by simp [cut,h]⟩
    rw [he,quad_add,quad_axis,dot_axis]
    exact ((ih (by omega)).add ((hA _).mul (IsZ.binom (hx i)))).add
      (IsZ.mul (lin_int hA hc i) (hx i))

#print axioms quad_int
#print axioms ev_unique
end Cyclic.Coord.Resolution
