import OrdersDenomQuantDefect

/-! Small displacements on the target lift at polynomial cost. The
source representatives in this result are arbitrary. Only the proof
of lattice detection takes place inside a unit box. -/

noncomputable section
namespace Cyclic.Orders.Nil
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e}

namespace Tri.Quant
variable {B ε R : ℝ} {k a n : ℕ}

def cost (a : ℕ) := exponent a a 6 + 1

theorem cost_pos (a : ℕ) : 1 ≤ cost a := Nat.succ_pos _

theorem le_cost (a : ℕ) : a ≤ cost a := by
  have he : a ≤ exponent a a 6 := by rw [exponent]; exact Nat.le_add_right _ _
  exact he.trans (Nat.le_succ _)

theorem threshold (hB : 2 ≤ B) (a : ℕ) : (B ^ cost a)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ B))

theorem small (hB : 2 ≤ B) (hε : ε ≤ (B^cost a)⁻¹) : radius B a 6 * ε < 1 := by
  have hp : 0 < B := by linarith
  have h0 : 0 < B ^ cost a := by positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε
    (pow_nonneg hp.le (exponent a a 6)))
  rw [← div_eq_mul_inv,div_lt_one h0]
  exact pow_lt_pow_right₀ (by linarith : 1 < B) (Nat.lt_succ_self _)

variable {φ : G.Hom J} {L : Vec e → Vec d}

theorem displacement (hB : 2 ≤ B) (hJ : J.ChartBound (B^a)) (hk : J.step ≤ a)
    (hφ : BoxLip (B^a) a φ.toFun) (hL : BoxLip (B^a) a L)
    (h : Retraction φ L) {x y : Vec d} {b : Vec e}
    (hb : ‖b‖ ≤ (B^cost a)⁻¹)
    (he : J.EquivMod (J.mul b (φ.toFun x)) (φ.toFun y)) :
    G.EquivMod y (G.mul (L b) x) := by
  obtain ⟨u,hxu,hu⟩ := G.fundamental x
  obtain ⟨v,hyv,hv⟩ := G.fundamental y
  have hm := (((φ.equiv hxu).mul_left b).symm.trans he).trans (φ.equiv hyv)
  have hz := defect_bound (by linarith : 1 ≤ B) hJ hk hφ hL h
    hu.norm_le hv.norm_le (hb.trans (threshold hB a))
  exact (hyv.trans (h.lift_small hm (hz.trans_lt (small hB hb)))).trans
    (hxu.symm.mul_left _)

theorem inverse_bound (hB : 2 ≤ B) (hJ : J.ChartBound (B^a)) (hk : J.step ≤ a)
    (hφ : BoxLip (B^a) a φ.toFun) (hL : BoxLip (B^a) a L)
    (h : Retraction φ L) {x y : Vec d} {b : Vec e}
    (hb : ‖b‖ ≤ (B^cost a)⁻¹)
    (he : J.EquivMod (J.mul b (φ.toFun x)) (φ.toFun y)) :
    G.dist x y ≤ B^cost a * ‖b‖ := by
  have hv := displacement hB hJ hk hφ hL h hb he
  rw [G.dist_congr (.refl x) hv]
  refine ((G.dist_step _ _).trans (hL.unit (hb.trans (threshold hB a)))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ B) (le_cost a)) (norm_nonneg _)

#print axioms displacement
#print axioms inverse_bound
end Tri.Quant
end Cyclic.Orders.Nil
end
