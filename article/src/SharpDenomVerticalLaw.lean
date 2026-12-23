import SharpDenomVerticalBilinear

/-! Exact ordered multiplication, conjugation and lattice translation
in the three coordinate layers. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


theorem first_mul (u v : Vec d) :
    part G 1 (G.mul u v) = part G 1 u + part G 1 v := by
  funext i
  exact G.mul_low (G.level_one u) (G.level_one v) (place G 1 i).val
    (by rw [(place G 1 i).property]; decide)

theorem s_mul_s (a b : Horiz G) :
    G.mul (s G a) (s G b) = point G (a+b) (C G a b) (F G a b) := by
  apply part_ext G
  · rw [first_mul,part_one,s,s,part_lift,part_lift]
  · rw [part_two]; rfl
  · rw [part_three]; rfl

theorem middle_mul_s (a : Horiz G) (x : Middle G) :
    G.mul (lift G 2 x) (s G a) = point G a x (-D G a x) := by
  apply part_ext G
  · rw [first_mul,part_one,s,part_lift,part_other G 1 x (by decide),zero_add]
  · rw [part_two]
    funext i
    rw [part_apply,G.mul_low (level_lift G 2 x) (G.level_one _)
      _ (by rw [(place G 2 i).property]; decide),lift_at,s,
      lift_off G a (by rw [(place G 2 i).property]; decide),add_zero]
  · rw [part_three,D,neg_neg]

theorem V_mul_s (a : Horiz G) (x : Middle G) (z : Top G) :
    G.mul (V G x z) (s G a) = point G a x (z-D G a x) := by
  rw [V_eq,G.assoc,top_central,← G.assoc,middle_mul_s,top_right]
  simp only [point,V,map_neg,map_sub]
  abel

theorem conjugation (a : Horiz G) (x : Middle G) (z : Top G) :
    G.mul (G.mul (s G a) (V G x z)) (G.inv (s G a)) = V G x (z+D G a x) := by
  have he := V_mul_s G a x (z+D G a x)
  rw [add_sub_cancel_right,point_eq] at he
  rw [← he,G.mul_inv_cancel_right]

theorem mul_point (a b : Horiz G) (x y : Middle G) (z w : Top G) :
    G.mul (point G a x z) (point G b y w) =
      point G (a+b) (x+y+C G a b) (z+w+F G a b-D G b x) := by
  rw [point_eq G a,point_eq G b,← G.assoc,G.assoc (s G a) (V G x z),
    V_mul_s,point_eq G b,← G.assoc,s_mul_s,point_right,point_right]
  congr 1 <;> abel

theorem section_shift (a n : Horiz G) :
    s G (a+n) = G.mul (G.mul (s G a) (s G n)) (V G (w₂ G a n) (w₃ G a n)) := by
  rw [s_mul_s,point_right,w₂,w₃,add_neg_cancel,add_neg_cancel]
  simp [point,V]

theorem point_shift (a n : Horiz G) (x : Middle G) (z : Top G) :
    G.mul (point G (a+n) x z) (G.inv (s G n)) =
      point G a (w₂ G a n+x) (w₃ G a n+z+D G n (w₂ G a n+x)) := by
  rw [point_eq,section_shift,G.assoc (G.mul (s G a) (s G n)),mul_V,G.assoc (s G a),
    G.assoc (s G a),conjugation,← point_eq]

theorem project_translate (a n : Horiz G) (x : Middle G) (z : Top G) (hn : integral n) :
    G.project (point G (a+n) x z) =
      G.project (point G a (w₂ G a n+x) (w₃ G a n+z+D G n (w₂ G a n+x))) := by
  rw [← point_shift]
  exact G.project_eq.mpr (G.equiv_mul (G.inv_integral (integral_lift G 1 hn)) _)

theorem comm_V (a : Horiz G) (x : Middle G) (z : Top G) :
    G.comm (s G a) (V G x z) = lift G 3 (D G a x) := by
  have he : G.mul (lift G 3 (D G a x)) (G.mul (V G x z) (s G a)) =
      G.mul (s G a) (V G x z) := by
    rw [V_mul_s,top_left,← point_eq]
    simp only [point,V,map_sub]
    abel
  rw [Model.comm,← he,G.mul_inv_cancel_right]

theorem comm_horizontal (a b : Horiz G) :
    part G 2 (G.comm (s G a) (s G b)) = B G a b := by
  let c := G.comm (s G a) (s G b)
  have hc : G.level 2 c := G.level_comm (G.level_one _) (G.level_one _)
  have he : G.mul c (G.mul (s G b) (s G a)) = G.mul (s G a) (s G b) := by
    unfold c Model.comm
    rw [G.inv_mul_cancel_right]
  have hs : part G 2 c + C G b a = C G a b := by
    rw [C,C,← he]
    funext i
    rw [part_apply,G.mul_low hc (G.level_one _) _ (by rw [(place G 2 i).property]; decide)]
    rfl
  exact eq_sub_of_add_eq hs

#print axioms V_mul_s
#print axioms conjugation
#print axioms mul_point
#print axioms project_translate
#print axioms comm_V
#print axioms comm_horizontal

end Cyclic.Sharp.Vertical
end
