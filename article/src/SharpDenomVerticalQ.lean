import SharpDenomVerticalDefs

/-! The ordered horizontal section and the vertical torus fibres. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


theorem count_sum : count G 1 + count G 2 + count G 3 = d := by
  have h := (split G).finrank_eq
  simp only [Horiz,Middle,Top,Vec,Module.finrank_prod,Module.finrank_fin_fun] at h
  omega

theorem level_lift (k : ℕ) (x : Vec (count G k)) : G.level k (lift G k x) :=
  fun _ hi => lift_off G x hi.ne

theorem level_V (x : Middle G) (z : Top G) : G.level 2 (V G x z) := by
  intro i hi
  exact (congrArg₂ (· + ·) (level_lift G 2 x i hi)
    (level_lift G 3 z i (by omega))).trans (add_zero _)

theorem integral_lift (k : ℕ) {x : Vec (count G k)} (h : integral x) :
    integral (lift G k x) := by
  intro i
  rw [lift_apply]
  split
  next => exact h _
  next => exact ⟨0,by simp⟩

theorem integral_part (k : ℕ) {x : Vec d} (h : integral x) : integral (part G k x) :=
  fun i => h (place G k i).val

theorem top_left (x : Vec d) (z : Top G) : G.mul (lift G 3 z) x = lift G 3 z + x := by
  funext i
  exact G.mul_low (level_lift G 3 z) (G.level_one x) i (Nat.lt_succ_of_le (G.degree i))

theorem top_right (x : Vec d) (z : Top G) : G.mul x (lift G 3 z) = x + lift G 3 z := by
  funext i
  exact G.mul_low (G.level_one x) (level_lift G 3 z) i (Nat.lt_succ_of_le (G.degree i))

theorem top_central (x : Vec d) (z : Top G) :
    G.mul (lift G 3 z) x = G.mul x (lift G 3 z) := by rw [top_left,top_right,add_comm]

theorem V_eq (x : Middle G) (z : Top G) :
    V G x z = G.mul (lift G 2 x) (lift G 3 z) := (top_right G _ _).symm

theorem mul_V (x y : Middle G) (z w : Top G) :
    G.mul (V G x z) (V G y w) = V G (x+y) (z+w) := by
  have he : G.mul (V G x z) (V G y w) = V G x z + V G y w := by
    funext i
    exact G.mul_low (level_V G x z) (level_V G y w) i (Nat.lt_succ_of_le (G.degree i))
  rw [he,V,V,V,map_add,map_add]
  abel

theorem V_comm (x y : Middle G) (z w : Top G) :
    G.mul (V G x z) (V G y w) = G.mul (V G y w) (V G x z) := by
  rw [mul_V,mul_V,add_comm x,add_comm z]

theorem integral_V {x : Middle G} {z : Top G} (hx : integral x) (hz : integral z) :
    integral (V G x z) := by
  rw [V_eq]
  exact G.mul_integral (integral_lift G 2 hx) (integral_lift G 3 hz)

theorem point_eq (a : Horiz G) (x : Middle G) (z : Top G) :
    point G a x z = G.mul (s G a) (V G x z) := by
  apply (G.ordered _ _ _).symm
  intro i j hi hj
  have hw : G.w i = 1 := by
    by_contra h
    exact hi (lift_off G a h)
  have hw' : 2 ≤ G.w j := le_of_not_gt fun h => hj (level_V G x z j h)
  by_contra! h
  have := G.sorted h.le
  omega

theorem point_integral (a : Horiz G) (x : Middle G) (z : Top G) :
    integral (point G a x z) ↔ integral a ∧ integral x ∧ integral z := by
  constructor
  · intro h
    exact ⟨by simpa only [part_one] using integral_part G 1 h,
      by simpa only [part_two] using integral_part G 2 h,
      by simpa only [part_three] using integral_part G 3 h⟩
  · rintro ⟨ha,hx,hz⟩
    rw [point_eq]
    exact G.mul_integral (integral_lift G 1 ha) (integral_V G hx hz)

theorem point_right (a : Horiz G) (x y : Middle G) (z w : Top G) :
    G.mul (point G a x z) (V G y w) = point G a (x+y) (z+w) := by
  rw [point_eq,G.assoc,mul_V,← point_eq]

theorem project_shift (a : Horiz G) (x y : Middle G) (z w : Top G)
    (hy : integral y) (hw : integral w) :
    G.project (point G a (x+y) (z+w)) = G.project (point G a x z) := by
  rw [← point_right]
  exact (G.project_eq.mpr (G.equiv_mul (integral_V G hy hw) _)).symm

theorem Q_torus (a : Horiz G) (x : Middle G) (z : Top G) :
    Q G a (Ext.torus x) (Ext.torus z) = G.project (point G a x z) := by
  have he {k : ℕ} (v : Vec k) :
      Ext.rep (Ext.torus v) + (fun i => (Ext.floorTuple v i : ℝ)) = v := by
    funext i
    rw [Pi.add_apply,Ext.rep_torus,sub_add_cancel]
  have hi {k : ℕ} (v : Vec k) : integral (fun i => (Ext.floorTuple v i : ℝ)) :=
    fun i => ⟨_,rfl⟩
  have h := project_shift G a (Ext.rep (Ext.torus x)) _ (Ext.rep (Ext.torus z)) _ (hi x) (hi z)
  rw [he,he] at h
  exact h.symm

#print axioms count_sum
#print axioms point_eq
#print axioms Q_torus
end Cyclic.Sharp.Vertical
end
