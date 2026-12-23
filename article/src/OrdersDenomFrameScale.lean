import OrdersCoordLogGroup
import SharpDenomSparseFactor

/-! A common dilation makes every rational direction integral under
the exponential, simultaneously on the whole integer grid. No
commutativity of the chosen directions is needed. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset Cyclic.Sharp.Vertical
open Cyclic.Sharp (Z Torus Ext)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d r : ℕ} {G : Model d} {N : Submodule ℚ (VecQ d)}

namespace GridScale
open Cyclic.Sharp.Balance (Word)
abbrev whole (x : ℝ) := ∃ z : ℤ, x = (z:ℝ)

lemma add {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩

lemma mul {x y : ℝ} (hx : whole x) (hy : whole y) : whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩

lemma multiple {m n : ℕ} {x : ℝ} (hm : m ∣ n) (h : whole (m*x)) : whole (n*x) := by
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc]
  exact mul ⟨k,by simp⟩ h

lemma scaled {x : Vec d} (hx : integral x) (n : ℕ) : integral ((n:ℝ) • x) :=
  fun i => mul ⟨n,by simp⟩ (hx i)

variable {w : Fin d → ℕ} {k : ℕ} {f : Vec d → Vec d → ℝ}

lemma denominator (h : Word w k f) :
    ∃ m : ℕ, 0 < m ∧ ∀ x y, integral x → integral y → whole (m * f x y) := by
  induction h with
  | const q =>
    refine ⟨q.den,q.den_pos,fun _ _ _ _ => ⟨q.num,?_⟩⟩
    dsimp only
    exact_mod_cast q.den_mul_eq_num
  | left i _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    exact ⟨m,hm,fun x y hx hy => by rw [mul_left_comm]; exact mul (hx i) (h x y hx hy)⟩
  | right i _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    exact ⟨m,hm,fun x y hx hy => by rw [mul_left_comm]; exact mul (hy i) (h x y hx hy)⟩
  | add _ _ ih ig =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn,g⟩ := ig
    refine ⟨m*n,Nat.mul_pos hm hn,fun x y hx hy => ?_⟩
    rw [mul_add]
    exact add (multiple (dvd_mul_right m n) (h x y hx hy))
      (multiple (dvd_mul_left n m) (g x y hx hy))
  | mono _ _ ih => exact ih

lemma dilation (h : Word w k f) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ x y, integral x → integral y →
      whole (f ((n:ℝ) • x) ((n:ℝ) • y) - f 0 0) := by
  induction h with
  | const q => exact ⟨1,by decide,fun _ _ _ _ _ _ => ⟨0,by simp⟩⟩
  | left i h _ =>
    obtain ⟨m,hm,hd⟩ := denominator h
    refine ⟨m,hm,fun n hn x y hx hy => ?_⟩
    dsimp only
    rw [Pi.zero_apply,zero_mul,sub_zero,Pi.smul_apply,smul_eq_mul,mul_comm (n:ℝ),mul_assoc]
    exact mul (hx i) (multiple hn (hd _ _ (scaled hx n) (scaled hy n)))
  | right i h _ =>
    obtain ⟨m,hm,hd⟩ := denominator h
    refine ⟨m,hm,fun n hn x y hx hy => ?_⟩
    dsimp only
    rw [Pi.zero_apply,zero_mul,sub_zero,Pi.smul_apply,smul_eq_mul,mul_comm (n:ℝ),mul_assoc]
    exact mul (hy i) (multiple hn (hd _ _ (scaled hx n) (scaled hy n)))
  | add _ _ ih ig =>
    obtain ⟨m,hm,h⟩ := ih
    obtain ⟨n,hn,g⟩ := ig
    refine ⟨m*n,Nat.mul_pos hm hn,fun q hq x y hx hy => ?_⟩
    rw [add_sub_add_comm]
    exact add (h q ((dvd_mul_right m n).trans hq) x y hx hy)
      (g q ((dvd_mul_left n m).trans hq) x y hx hy)
  | mono _ _ ih => exact ih

theorem extend_denom (φ : VecQ r →ₗ[ℚ] VecQ d) :
    ∃ m : ℕ, 0 < m ∧ ∀ x, integral x → integral ((m:ℝ) • extendQ φ x) := by
  obtain ⟨m,hm,hd⟩ := Sharp.Sparse.clear_array (fun p : Fin d × Fin r =>
    φ (Pi.single p.2 1) p.1)
  choose z hz using hd m dvd_rfl
  refine ⟨m,hm,fun x hx j => ?_⟩
  choose a ha using hx
  refine ⟨∑ i, z (j,i) * a i,?_⟩
  conv_lhs => rw [← unit_expansion x,map_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro i _
  have he : (z (j,i):ℝ) = (m:ℝ) * (φ (Pi.single i 1) j:ℝ) := by exact_mod_cast hz (j,i)
  rw [map_smul,← realQ_unit,extendQ_apply,Pi.smul_apply,smul_eq_mul,ha,Int.cast_mul,he]
  change _ * (_ * (φ (Pi.single i 1) j:ℝ)) = _
  ring

end GridScale

namespace Model
variable (G)

theorem exp_grid :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ x, integral x → integral (G.exp ((n:ℝ) • x)) := by
  choose q hq hd using fun i => GridScale.dilation (G.exp_word .fst i)
  refine ⟨∏ i, q i,prod_pos (fun i _ => hq i),fun n hn x hx i => ?_⟩
  have h := hd i n ((dvd_prod_of_mem q (mem_univ i)).trans hn) x 0 hx integral_zero
  simpa only [G.exp_zero,Pi.zero_apply,sub_zero] using h

theorem exp_grid_map (φ : VecQ r →ₗ[ℚ] VecQ d) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ x, integral x →
      integral (G.exp ((n:ℝ) • extendQ φ x)) := by
  obtain ⟨q,hq,hd⟩ := G.exp_grid
  obtain ⟨a,ha,hφ⟩ := GridScale.extend_denom φ
  refine ⟨q*a,Nat.mul_pos hq ha,?_⟩
  rintro _ ⟨k,rfl⟩ x hx
  rw [Nat.mul_right_comm,Nat.cast_mul,mul_smul]
  exact hd _ (dvd_mul_right _ _) _ (hφ x hx)

#print axioms exp_grid
#print axioms exp_grid_map
end Model
end Cyclic.Orders.Nil
end
