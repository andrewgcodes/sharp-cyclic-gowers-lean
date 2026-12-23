import SharpDenomVerticalIdeal

/-! In degree three the commutator subgroup is additive. Conjugating
one of its elements adds precisely one Lie bracket. -/

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Vertical
open scoped Classical BigOperators commutatorElement
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

namespace LieBound

lemma mul₂ {x y : Vec d} (hx : G.level 2 x) (hy : G.level 2 y) :
    G.mul x y = x+y := by
  funext i
  exact G.mul_low hx hy i (by have := G.degree i; omega)

lemma comm₂ (x y : Vec d) : G.level 2 (G.comm x y) :=
  G.level_comm (G.level_one x) (G.level_one y)

lemma triple₃ (x y z : Vec d) : G.level 3 (lieCoord G x (G.comm y z)) :=
  lie_level G (G.level_one x) (comm₂ G y z)

lemma fourth (w x y z : Vec d) : lieCoord G w (lieCoord G x (G.comm y z)) = 0 :=
  G.level_four (lie_level G (G.level_one w) (triple₃ G x y z))

lemma of_mul (x y : Vec d) : G.ofVec (G.mul x y) = G.ofVec x * G.ofVec y := rfl

lemma comm_mul_left (x y z : Vec d) :
    G.comm (G.mul x y) z = G.mul (G.mul (G.comm x (G.comm y z)) (G.comm y z)) (G.comm x z) := by
  apply G.ofVec.injective
  simp only [of_mul,Model.comm_eq]
  rw [commutatorElement_mul_left_eq_conj_mul,← conj_eq_commutatorElement_mul]
  rfl

lemma comm_mul_right (x y z : Vec d) :
    G.comm x (G.mul y z) = G.mul (G.comm x y) (G.mul (G.comm y (G.comm x z)) (G.comm x z)) := by
  apply G.ofVec.injective
  simp only [of_mul,Model.comm_eq]
  rw [commutatorElement_mul_right_eq_mul_conj]
  conv_rhs => rw [← conj_eq_commutatorElement_mul,MulAut.conj_apply]
  simp only [mul_assoc]

lemma comm_vertical (x : Vec d) {y : Vec d} (hy : G.level 2 y) :
    G.comm x y = lieCoord G x y := by
  have hz : part G 1 y = 0 := funext fun i =>
    hy (place G 1 i).val (by rw [(place G 1 i).property]; decide)
  have he : y = V G (part G 2 y) (part G 3 y) := by
    simpa only [point,s,hz,map_zero,zero_add] using (point_parts G y).symm
  have hv (a b : Middle G) (z w : Top G) : G.comm (V G a z) (V G b w) = 0 := by
    rw [Model.comm,V_comm,G.mul_inv]
  rw [he,lie_any_V]
  conv_lhs => rw [← point_parts G x,point_eq,comm_mul_left,hv]
  rw [show ∀ z, G.comm z 0 = 0 by intro z; simp [Model.comm],
    G.zero_mul,G.zero_mul,comm_V]

lemma comm_left (x y z : Vec d) : G.comm (G.mul x y) z =
    G.comm x z + G.comm y z + lieCoord G x (G.comm y z) := by
  rw [comm_mul_left,mul₂ G (G.level_mul (comm₂ G _ _) (comm₂ G _ _)) (comm₂ G _ _),
    mul₂ G (comm₂ G _ _) (comm₂ G _ _),comm_vertical G x (comm₂ G _ _)]
  abel

lemma comm_right (x y z : Vec d) : G.comm x (G.mul y z) =
    G.comm x y + G.comm x z + lieCoord G y (G.comm x z) := by
  rw [comm_mul_right,mul₂ G (comm₂ G _ _) (G.level_mul (comm₂ G _ _) (comm₂ G _ _)),
    mul₂ G (comm₂ G _ _) (comm₂ G _ _),comm_vertical G y (comm₂ G _ _)]
  abel

lemma comm_cont : Continuous (fun p : Vec d × Vec d => G.comm p.1 p.2) :=
  G.continuous_mul.comp (G.continuous_mul.prodMk
    (G.continuous_inv.comp (G.continuous_mul.comp continuous_swap)))

#print axioms comm_left
#print axioms comm_right
end LieBound
end Cyclic.Sharp.Obstruction
end
