import DescentSharpDigits
import DescentSharpAvoid
import DenomExactPalette

/-! On every internal cube, each digit has constant first differences
on parallel edges. Products of two digits have zero third difference.
The general internal cube count then gives the required density. -/
noncomputable section
namespace Cyclic.DescentSharp
open Counting Cube Finset
open scoped Classical
set_option autoImplicit false

variable {n b p : ℕ} [NeZero b]

def pull (b : ℕ) [NeZero b] (w : Index n → ℤ) (x : ZMod p) := label w (decode n b x)

lemma pull_encode (hp : limit n b < p) (w : Index n → ℤ) (x : Grid n b) :
    pull b w (encode p x) = label w x := by
  rw [pull,decode_encode hp]

lemma pull_eq (w : Index n → ℤ) (x : ZMod p) :
    pull b w x = ∑ a, w a * coord n b (Fin.castAdd n a.1) x * coord n b (Fin.natAdd n a.2) x := by
  simp only [pull,label,coord,digits,Fin.append_left,Fin.append_right]

variable {x a u v : ZMod p}

lemma digit_cube (hp : limit n b < p) (h : inCube (domain n b p) x a u v) (i : Fin (n+n)) :
    let f := coord n b i (p := p)
    f (x+a+u) = f (x+a) + f (x+u) - f x ∧
    f (x+a+v) = f (x+a) + f (x+v) - f x ∧
    f (x+u+v) = f (x+u) + f (x+v) - f x ∧
    f (x+a+u+v) = f (x+a) + f (x+u) + f (x+v) - 2 * f x := by
  obtain ⟨hx,ha,hu,hau,hv,hav,huv,hauv⟩ := h
  have e₁ := coord_sum hp i hau hx ha hu (by abel)
  have e₂ := coord_sum hp i hav hx ha hv (by abel)
  have e₃ := coord_sum hp i huv hx hu hv (by abel)
  have e₄ := coord_sum hp i hauv hx hau hv (by abel)
  exact ⟨eq_sub_of_add_eq e₁,eq_sub_of_add_eq e₂,eq_sub_of_add_eq e₃,by omega⟩

lemma product_cube (hp : limit n b < p) (h : inCube (domain n b p) x a u v)
    (c : ℤ) (i j : Fin (n+n)) :
    cubeZero (fun t => c * coord n b i t * coord n b j t) x a u v := by
  obtain ⟨i₁,i₂,i₃,i₄⟩ := digit_cube hp h i
  obtain ⟨j₁,j₂,j₃,j₄⟩ := digit_cube hp h j
  simp only [cubeZero,Cube.deriv,show x+u+a=x+a+u by abel,show x+v+a=x+a+v by abel,
    show x+u+v+a=x+a+u+v by abel,i₁,i₂,i₃,i₄,j₁,j₂,j₃,j₄]
  ring

theorem pull_cube (hp : limit n b < p) (w : Index n → ℤ)
    (h : inCube (domain n b p) x a u v) : cubeZero (pull b w) x a u v := by
  simp only [cubeZero,Cube.deriv,pull_eq,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  exact product_cube hp h (w i) (Fin.castAdd n i.1) (Fin.natAdd n i.2)

theorem all_exact (hp : limit n b < p) (w : Index n → ℤ) (t : Box (ZMod p))
    (ht : internal (domain n b p) t) : delta (pull b w) t = 0 := by
  rcases t with ⟨x,a,u,v⟩
  exact (delta_zero _ _ _ _ _).mpr (pull_cube hp w ((vtx _ _ _ _).mp ht))

variable [NeZero p]

def bits (n : ℕ) := (2*n+1)*8

theorem many_cubes (hp : limit n b < p) (w : Index n → ℤ)
    (ha : size (ZMod p)/(2:ℝ)^(2*n+1) ≤ num (domain n b p)) :
    size (ZMod p)^4/(2:ℝ)^bits n ≤ cubeCount (domain n b p) (fun x => (pull b w x : ℚ)) := by
  have he := Denom.Exact.internal_mass (by norm_num : (2:ℝ) ≤ 2) ha
  rw [le_pr,box_size,div_mul_eq_mul_div,one_mul] at he
  apply le_trans _ (valid_count (domain n b p) (fun x => (pull b w x : ℚ))).le
  apply he.trans
  apply num_mono
  rintro ⟨x,a,u,v⟩ h
  refine ⟨h,?_⟩
  have hh := pull_cube hp w ((vtx x a u v).mp h)
  simp only [cubeZero,Cube.deriv] at hh ⊢
  exact_mod_cast hh

#print axioms all_exact
#print axioms many_cubes

end Cyclic.DescentSharp
