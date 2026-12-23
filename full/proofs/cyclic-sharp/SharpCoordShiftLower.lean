import SharpCoordNormalize

/-! In each weight the highest coefficient is unchanged on shifting.
In weight two the linear coefficient sees both horizontal translations. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

lemma middle_product (G : Model d) (x y : Vec d) : part G 2 (G.mul x y) =
    part G 2 x + part G 2 y + C G (part G 1 x) (part G 1 y) := by
  rw [← point_parts G x,← point_parts G y,mul_point,part_two,part_two,part_two,part_one,part_one]

lemma top_product (G : Model d) (x y : Vec d) : part G 3 (G.mul x y) =
    part G 3 x + part G 3 y + F G (part G 1 x) (part G 1 y) - D G (part G 1 y) (part G 2 x) := by
  rw [← point_parts G x,← point_parts G y,mul_point,part_three,part_three,part_three,
    part_one,part_one,part_two]

namespace Cycle
variable (g : Cycle G p)

lemma shift_part (h : ℤ) (k : ℕ) :
    part G k (lead k (g.shift h).path) = part G k (lead k g.path) :=
  funext fun i => g.shift_lead h k _ (place G k i).property

theorem shift_a (h : ℤ) : (g.shift h).a = g.a := g.shift_part h 1
theorem shift_c (h : ℤ) : (g.shift h).c = g.c := by rw [c,c,g.shift_part]
theorem shift_w (h : ℤ) : (g.shift h).w = g.w := by rw [w,w,g.shift_part]

lemma x_gamma_first (h : ℤ) :
    part G 1 (g.x h) + part G 1 (g.gamma h) = (h:ℝ) • g.a := by
  rw [← first_mul,g.x_mul_gamma,g.first]

theorem gamma_first (h : ℤ) :
    part G 1 (g.gamma h) = realZ (Ext.floorTuple ((h:ℝ) • g.a)) := by
  rw [← g.x_gamma_first]
  funext i
  have hz := integral_part G 1 (g.gamma_integral h)
  obtain ⟨z,hz⟩ := hz i
  have hx : ⌊part G 1 (g.x h) i⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr (g.x_box h (place G 1 i).val)
  simp only [realZ,Ext.floorTuple,Pi.add_apply,hz,Int.floor_add_intCast,hx,zero_add]

theorem x_first (h : ℤ) :
    part G 1 (g.x h) = Ext.rep (Ext.torus ((h:ℝ) • g.a)) := by
  have he := g.x_gamma_first h
  rw [g.gamma_first] at he
  funext i
  rw [Ext.rep_torus]
  exact congrFun (eq_sub_of_add_eq he) i

lemma shift_middle (h n : ℤ) :
    part G 2 (g.path (n+h)) = part G 2 (g.path h) + part G 2 ((g.shift h).path n) +
      C G (part G 1 (g.x h)) ((n:ℝ) • g.a) + C G ((n:ℝ) • g.a) (part G 1 (g.gamma h)) := by
  rw [← g.shift_recover h n,← g.x_mul_gamma h]
  simp only [middle_product,first_mul,(g.shift h).first,g.shift_a,← Clinear_apply,
    map_add,LinearMap.add_apply]
  abel

theorem shift_b (h : ℤ) : (g.shift h).b - g.b = g.t h := by
  have he := g.shift_middle h 1
  simp only [middle,g.shift_c,Int.cast_one,one_smul,one_pow,g.x_first,g.gamma_first,
    Int.cast_add] at he
  funext i
  have e := congrFun he i
  simp only [t,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e ⊢
  linear_combination -e

#print axioms shift_a
#print axioms shift_b
#print axioms shift_c
#print axioms shift_w
end Cycle
end Cyclic.Sharp.Balance
