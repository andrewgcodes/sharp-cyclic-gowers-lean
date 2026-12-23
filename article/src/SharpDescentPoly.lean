import SharpDescentDigits
import CoordLift

/-! On an internal cube the digit coordinates are affine, hence the
tensor frequencies are quadratic and their real pairing with a lifted
torus cube has Boolean degree at most three. -/
noncomputable section
namespace Cyclic.Sharp.Lower
open Coord Finset
open Cyclic.DescentSharp (Index digits)
set_option autoImplicit false

variable {r b k d : ℕ}

lemma real_vertex (h : Fin k → ℝ) (x : ℝ) : BoolPoly 1 (Gowers.vertex h x) := by
  have hs : BoolPoly 1 (fun t => ∑ j : Fin k, h j * mono {j} t) :=
    (BoolPoly.grading k).sum (f := fun j t => h j * mono {j} t)
      (fun j _ => BoolPoly.term _ (by simp) _)
  have e (t : Vertex k) : ∑ j : Fin k, h j * mono {j} t = ∑ j ∈ t, h j := by
    simp only [mono,singleton_subset_iff,mul_ite,mul_one,mul_zero]
    rw [sum_ite_mem,univ_inter]
  simp only [e] at hs
  exact (BoolPoly.const x).add hs

lemma digit_poly (hb : 0 < b) {x : Torus (dim r)} {h : Fin k → Torus (dim r)}
    {t : Vertex k → Pair r b} (ht : ∀ w, Gowers.vertex h x w ∈ tile (t w)) (i : Fin (r+r)) :
    BoolPoly 1 (fun w => (digits (t w) i:ℝ)) := by
  have he : Gowers.Affine (fun w => (digits (t w) i:ℝ)) := by
    intro w j hj
    dsimp only
    exact_mod_cast tile_square hb (ht (insert j w)) (ht ∅) (ht w) (ht {j})
      (Gowers.vertex_affine h x w j hj) i
  exact he.recover ▸ real_vertex _ _

lemma tensor_poly (hb : 0 < b) {x : Torus (dim r)} {h : Fin k → Torus (dim r)}
    {t : Vertex k → Pair r b} (ht : ∀ w, Gowers.vertex h x w ∈ tile (t w)) (a : Index r) :
    BoolPoly 2 (fun w => (tensor (t w) a:ℝ)) := by
  simpa only [digits,Fin.append_left,Fin.append_right,tensor,Int.cast_mul,Int.cast_natCast] using
    (digit_poly hb ht (Fin.castAdd r a.1)).mul (digit_poly hb ht (Fin.natAdd r a.2))

lemma freq_poly (hb : 0 < b) {x : Torus (dim r)} {h : Fin k → Torus (dim r)}
    {t : Vertex k → Pair r b} (ht : ∀ w, Gowers.vertex h x w ∈ tile (t w)) (i : Fin (dim r)) :
    BoolPoly 2 (fun w => (freq (t w) i:ℝ)) := by
  induction i using Fin.cases with
  | zero =>
    simp only [freq,Fin.cons_zero,Int.cast_zero]
    exact BoolPoly.const 0
  | succ i =>
    simp only [freq,Fin.cons_succ]
    exact tensor_poly hb ht _

def lift (h : Fin k → Torus d) (x : Torus d) (i : Fin d) :=
  Gowers.vertex (fun j => rep (h j i)) (rep (x i))

lemma coe_lift (h : Fin k → Torus d) (x : Torus d) (i : Fin d) (w : Vertex k) :
    (lift h x i w : UnitAddCircle) = Gowers.vertex h x w i := by
  have es : ((∑ j ∈ w, rep (h j i) : ℝ) : UnitAddCircle) = ∑ j ∈ w, h j i := by
    induction w using Finset.induction_on with
    | empty => simp
    | @insert j w hj ih => rw [sum_insert hj,sum_insert hj,AddCircle.coe_add,coe_rep,ih]
  simp only [lift,Gowers.vertex,AddCircle.coe_add,coe_rep,es,Pi.add_apply,Finset.sum_apply]

def phaseLift (h : Fin k → Torus (dim r)) (x : Torus (dim r)) (t : Vertex k → Pair r b)
    (w : Vertex k) := ∑ i, (freq (t w) i:ℝ) * lift h x i w

theorem cubic (hb : 0 < b) {x : Torus (dim r)} {h : Fin k → Torus (dim r)}
    {t : Vertex k → Pair r b} (ht : ∀ w, Gowers.vertex h x w ∈ tile (t w)) :
    BoolPoly 3 (phaseLift h x t) :=
  (BoolPoly.grading k).sum (f := fun i w => (freq (t w) i:ℝ) * lift h x i w)
    (fun i _ => (freq_poly hb ht i).mul (real_vertex _ _))

#print axioms coe_lift
#print axioms cubic

end Cyclic.Sharp.Lower
