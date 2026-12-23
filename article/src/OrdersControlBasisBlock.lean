import OrdersBalanceDefs
import OrdersCoordLogWord
import SharpControlUnimodular

/-! Integral block diagonal changes of variables respect the filtration
and preserve rational weighted polynomial substitution. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Balance (Word)
set_option autoImplicit false
variable {d e : ℕ} {w : Fin d → ℕ} {G : Model e}
  {p : Vec d → Vec d → Vec e}

lemma realPower (hp : G.WMap w p) {i : Fin e} {x : Vec e}
    (hx : integral x) (hl : G.level (G.w i) x) :
    G.WMap w (fun a b => G.exp (p a b i • G.log x)) := by
  apply G.exp_word
  intro j
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases h : G.w i ≤ G.w j
  · obtain ⟨q,hq⟩ := G.log_rat (rationalPoint_of_integral hx) j
    simpa only [hq,mul_comm (q:ℝ)] using ((hp i).mono h).scale q
  have he := G.log_diff (x := x) (y := 0) hl j (by omega)
  have hz : G.log x j = 0 := by simpa [hl j (by omega)] using he
  simp only [hz,mul_zero]
  exact Word.zero


lemma expand_axis (x : Vec e) : x = ∑ i, x i • axis i 1 := by
  funext j;simp [Finset.sum_apply,axis,mul_ite]

lemma lin_formula (A : Vec e →ₗ[ℝ] Vec e) (x : Vec e) (j : Fin e) :
    A x j = ∑ i, x i * A (axis i 1) j := by
  conv => lhs;rw [expand_axis x,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def Block (G : Model e) (A : Vec e →ₗ[ℝ] Vec e) :=
  (∀ x, integral x → integral (A x)) ∧
    ∀ i j, G.w j ≠ G.w i → A (axis i 1) j = 0

namespace Block
variable {A : Vec e →ₗ[ℝ] Vec e}

lemma agree (h : Block G A) {x y : Vec e} {k : ℕ} (he : G.Agree k x y) :
    G.Agree k (A x) (A y) := by
  intro j hj
  rw [lin_formula,lin_formula A y]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : G.w j = G.w i
  · rw [he i (by omega)]
  rw [h.2 i j hn,mul_zero,mul_zero]

lemma level (h : Block G A) {x : Vec e} {k : ℕ} (he : G.level k x) :
    G.level k (A x) := by
  have ht := h.agree (x := x) (y := 0) he
  rw [map_zero] at ht
  exact ht

lemma word (h : Block G A) (hp : G.WMap w p) : G.WMap w (fun x y => A (p x y)) := by
  intro j
  simp only [lin_formula A (p _ _) j]
  apply Word.sum (F := fun i x y => p x y i * A (axis i 1) j)
  intro i _
  by_cases ht : G.w j = G.w i
  · obtain ⟨a,ha⟩ := h.1 _ (by simpa using axis_int i 1) j
    simpa only [ha,Rat.cast_intCast,ht,mul_comm (a:ℝ)] using (hp i).scale a
  simp only [h.2 i j ht,mul_zero]
  exact Word.zero
end Block

#print axioms realPower
#print axioms Block.word
end Cyclic.Orders.Nil.Balance
