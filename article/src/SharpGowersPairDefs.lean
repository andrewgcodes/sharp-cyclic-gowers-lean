import SharpBalanceDefs

/-!
The first block keeps the original order of G, with coordinates
(a,t,z) of weights 1,1,2. The extra block x has weight two. In the
degree-two case there is no extra block and z is empty.
-/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)

def extra := if k = 3 then count G 2 else 0
abbrev dim := d + extra G k

def ix (j : Fin (extra G k)) : Fin (count G 2) :=
  ⟨j.val,lt_of_lt_of_le j.isLt (by unfold extra; split <;> simp)⟩

def put (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) : Vec (dim G k) :=
  Fin.append (point G a t z) (fun j => x (ix G k j))

def front : Vec (dim G k) →ₗ[ℝ] Vec d :=
  LinearMap.funLeft ℝ ℝ (Fin.castAdd (extra G k))

def hori (y : Vec (dim G k)) := part G 1 (front G k y)
def diff (y : Vec (dim G k)) := part G 2 (front G k y)
def high (y : Vec (dim G k)) := part G 3 (front G k y)
def back (y : Vec (dim G k)) : Middle G :=
  fun i => if h : i.val < extra G k then y (Fin.natAdd d ⟨i.val,h⟩) else 0

@[simp] lemma front_put (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    front G k (put G k a t x z) = point G a t z :=
  funext fun i => Fin.append_left (point G a t z) (fun j => x (ix G k j)) i

@[simp] lemma hori_put (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    hori G k (put G k a t x z) = a := by rw [hori,front_put,part_one]
@[simp] lemma diff_put (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    diff G k (put G k a t x z) = t := by rw [diff,front_put,part_two]
@[simp] lemma high_put (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    high G k (put G k a t x z) = z := by rw [high,front_put,part_three]

@[simp] lemma back_put_three (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    back G 3 (put G 3 a t x z) = x := by
  funext i
  rw [back,dif_pos (show i.val < extra G 3 from i.isLt),put,Fin.append_right]
  rfl

@[simp] lemma back_two (y : Vec (dim G 2)) : back G 2 y = 0 := by
  funext i
  simp [back,extra]

lemma put_left (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) (i : Fin d) :
    put G k a t x z (Fin.castAdd _ i) = point G a t z i :=
  Fin.append_left _ _ _

lemma put_right (a : Horiz G) (t x : Middle G) (z : Vertical.Top G)
    (i : Fin (extra G k)) : put G k a t x z (Fin.natAdd d i) = x (ix G k i) :=
  Fin.append_right _ _ _

lemma recover (y : Vec (dim G k)) :
    put G k (hori G k y) (diff G k y) (back G k y) (high G k y) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [put_left,hori,diff,high,point_parts]
    rfl
  · rw [put_right,back,dif_pos (show (ix G k j).val < extra G k from j.isLt)]
    rfl

lemma put_add (a b : Horiz G) (t u x y : Middle G) (z w : Vertical.Top G) :
    put G k a t x z + put G k b u y w = put G k (a+b) (t+u) (x+y) (z+w) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.add_apply,put_left,point,s,V,map_add]
    abel
  · simp only [Pi.add_apply,put_right]

@[simp] lemma put_zero : put G k 0 0 0 0 = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [put_left,point,s,V]
  · simp [put_right]

lemma put_integral {a : Horiz G} {t x : Middle G} {z : Vertical.Top G}
    (ha : integral a) (ht : integral t) (hx : integral x) (hz : integral z) :
    integral (put G k a t x z) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [put_left]
    exact (point_integral _ _ _ _).mpr ⟨ha,ht,hz⟩ j
  · rw [put_right]
    exact hx _

lemma integral_parts {y : Vec (dim G k)} (hy : integral y) :
    integral (hori G k y) ∧ integral (diff G k y) ∧ integral (back G k y) ∧ integral (high G k y) := by
  have h : integral (front G k y) := fun i => hy _
  refine ⟨integral_part G 1 h, integral_part G 2 h, ?_, integral_part G 3 h⟩
  intro j
  rw [back]
  split
  · exact hy _
  · exact ⟨0,by simp⟩

lemma top_empty (hd : degree G 2) (z : Vertical.Top G) : z = 0 := by
  funext i
  have := hd (place G 3 i).val
  rw [(place G 3 i).property] at this
  omega

#print axioms recover

end Cyclic.Sharp.Balance.Pair
end
