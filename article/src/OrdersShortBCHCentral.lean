import OrdersShortMixedCoefficient
import OrdersShortBCHPowers

/-! The central commutator case of BCH. The polynomial ray identity
determines the linear and quadratic terms. The second one is exactly
the scalar extension of the rational bracket divided by two. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}
open Filter Topology

namespace BCH
lemma continuous_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t : ℝ, t ≠ 0 → f t = g t) : f 0 = g 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0:ℝ))
    hf.continuousWithinAt.tendsto hg.continuousWithinAt.tendsto
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he t ht

lemma identify {a b z : ℝ} {φ : ℝ → ℝ} (hf : Continuous φ)
    (he : ∀ t : ℝ, t*a + t*(t-1)/2*z - t*b = t^2 * φ t) :
    a = b + z / 2 ∧ 2 * φ 0 = z := by
  have he' (t : ℝ) (ht : t ≠ 0) : a + (t-1)/2*z - b = t * φ t := by
    apply mul_left_cancel₀ ht
    linarith only [he t]
  have hz := continuous_zero (f := fun t => a + (t-1)/2*z - b)
    (g := fun t => t * φ t) (by fun_prop) (by fun_prop) he'
  have ha : a = b + z / 2 := by linarith only [hz]
  refine ⟨ha,?_⟩
  have hh : φ 0 = z/2 := by
    refine continuous_zero (g := fun _ => z/2) hf continuous_const ?_
    intro t ht
    apply mul_left_cancel₀ ht
    linarith only [he' t ht,ha]
  linarith only [hh]
end BCH

namespace Model
variable (G) {x y z : Vec d}
variable (h : ∀ w, G.mul w (G.exp z) = G.mul (G.exp z) w)
    (hz : G.log (G.comm (G.exp x) (G.exp y)) = z)
include h hz in
theorem central_terms :
    G.logMul x y = x+y+(1/2:ℝ) • z ∧ extendC G.bracketQ x y = z := by
  have hi (i : Fin d) : G.logMul x y i = x i+y i+z i/2 ∧ extendC G.bracketQ x y i = z i := by
    obtain ⟨φ,hφ,h₀,he⟩ := G.bracketQ_spec x y i
    simp only [G.central_contracted h hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [← h₀]
    exact BCH.identify hφ he
  refine ⟨?_,funext fun i => (hi i).2⟩
  funext i
  rw [(hi i).1,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

include h hz in
theorem central_bracket : extendC G.bracketQ x y = z := (G.central_terms h hz).2

include h hz in
theorem central_bch :
    G.mul (G.exp x) (G.exp y) = G.mul (G.exp (x+y)) (G.exp ((1/2:ℝ) • z)) := by
  rw [← G.exp_logMul,(G.central_terms h hz).1,G.exp_add_of_commute (G.central_line (h _) _)]

theorem bracket_alt (x : Vec d) : extendC G.bracketQ x x = 0 := by
  apply G.central_bracket
  · intro w
    simp
  simp [comm]

theorem bracket_skew (x y : Vec d) : extendC G.bracketQ x y = -extendC G.bracketQ y x := by
  have hh := G.bracket_alt (x+y)
  simp only [map_add,LinearMap.add_apply,G.bracket_alt,zero_add,add_zero] at hh
  exact eq_neg_of_add_eq_zero_right hh

theorem bracketQ_alt (x : VecQ d) : G.bracketQ x x = 0 := by
  apply BCH.rat_injective
  rw [← extendC_apply,G.bracket_alt,realQ_zero]

theorem bracketQ_skew (x y : VecQ d) : G.bracketQ x y = -G.bracketQ y x := by
  have hh := G.bracketQ_alt (x+y)
  simp only [map_add,LinearMap.add_apply,G.bracketQ_alt,zero_add,add_zero] at hh
  exact eq_neg_of_add_eq_zero_right hh

#print axioms central_bracket
#print axioms central_bch
#print axioms bracketQ_skew
end Model
end Cyclic.Orders.Nil
end
