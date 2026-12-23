import SharpGowersPairCross

/-! Multiplication in the group of synchronized pairs modulo the
diagonal highest layer. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


def correction (x y : Vec (dim G k)) :=
  put G k 0 0 (C G (hori G k x) (hori G k y)) (-D G (hori G k y) (diff G k x))

def op (x y : Vec (dim G k)) := x + y + correction G k x y

lemma op_put (a b : Horiz G) (t u x y : Middle G) (z w : Vertical.Top G) :
    op G k (put G k a t x z) (put G k b u y w) =
      put G k (a+b) (t+u) (x+y+C G a b) (z+w-D G b t) := by
  simp only [op,correction,hori_put,diff_put,put_add,add_zero,sub_eq_add_neg]

lemma decompose (v : Vec (dim G k)) : ∃ a t x z, v = put G k a t x z :=
  ⟨_,_,_,_,(recover G k v).symm⟩

lemma op_assoc (x y z : Vec (dim G k)) :
    op G k (op G k x y) z = op G k x (op G k y z) := by
  obtain ⟨a,t,u,r,rfl⟩ := decompose G k x
  obtain ⟨b,w,v,s,rfl⟩ := decompose G k y
  obtain ⟨c,o,j,p,rfl⟩ := decompose G k z
  simp only [op_put,← Clinear_apply,← Dlinear_apply,map_add,LinearMap.add_apply]
  congr 1 <;> abel

lemma correction_cross (i : Fin (dim G k)) :
    Cross (wt G k) (wt G k i) (fun x y => correction G k x y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [correction,put_left,point,V,s,map_zero,zero_add,wt_left]
    by_cases he : G.w j = 3
    · simp only [lift_apply,Pi.neg_apply,he,lt_self_iff_false,if_false]
      exact D_cross G k _
    · simp only [fun z => lift_off G z he]
      exact Cross.zero
  · simp only [correction,put_right,wt_right]
    exact C_cross G k _

lemma correction_integral {x y : Vec (dim G k)} (hx : integral x) (hy : integral y) :
    integral (correction G k x y) := by
  obtain ⟨ha,ht,-,-⟩ := integral_parts G k hx
  have hb := (integral_parts G k hy).1
  refine put_integral G k integral_zero integral_zero (C_integral G ha hb) ?_
  rw [← zero_sub]
  exact integral_zero.sub (D_integral G hb ht)

lemma op_ordered (x y : Vec (dim G k))
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : op G k x y = x+y := by
  have hs (a b : ℕ) : G.mul (lift G a (part G a (front G k x)))
      (lift G b (part G b (front G k y))) =
        lift G a (part G a (front G k x)) + lift G b (part G b (front G k y)) := by
    apply G.ordered
    intro i j hi hj
    rw [lift_part] at hi hj
    have hx : front G k x i ≠ 0 := fun he => hi (by simp [he])
    have hy : front G k y j ≠ 0 := fun he => hj (by simp [he])
    exact h (Fin.castAdd (extra G k) i) (Fin.castAdd (extra G k) j) hx hy
  have hc : C G (hori G k x) (hori G k y) = 0 := by
    simp only [C,s,hori,hs,map_add,part_other G 2 _ (by decide : 2 ≠ 1),add_zero]
  have hd : D G (hori G k y) (diff G k x) = 0 := by
    simp only [D,s,hori,diff,hs,map_add,part_other G 3 _ (by decide : 3 ≠ 1),
      part_other G 3 _ (by decide : 3 ≠ 2),add_zero,neg_zero]
  rw [op,correction,hc,hd,neg_zero,put_zero,add_zero]

def model : Model (dim G k) where
  w := wt G k
  positive i := (wt_bounds G k i).1
  degree i := (wt_bounds G k i).2.trans (by decide)
  sorted := wt_mono G k
  mul := op G k
  assoc := op_assoc G k
  ordered := op_ordered G k
  law i := by
    simp only [op,Pi.add_apply,add_sub_cancel_left]
    exact correction_cross G k i
  mul_integral hx hy := integral_sum (integral_sum hx hy) (correction_integral G k hx hy)

lemma model_degree (hk : k=2 ∨ k=3) (hd : degree G k) : degree (model G k) (k-1) := by
  intro i
  change wt G k i ≤ _
  rcases hk with rfl | rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [wt_left,if_pos (Nat.lt_succ_of_le (hd j))]
    · exact Fin.elim0 j
  · exact (wt_bounds G _ i).2

#print axioms model
#print axioms model_degree

end Cyclic.Sharp.Balance.Pair
end
